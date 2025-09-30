import sys
import simpy
import random
import math

from PyQt5.QtGui import (QPen, QBrush, QColor, QPainter, QPalette,
                         QFont, QRadialGradient, QLinearGradient, QPolygonF)
from PyQt5.QtWidgets import (QApplication, QMainWindow, QWidget, QPushButton,
                             QGraphicsScene, QGraphicsView, QVBoxLayout, QHBoxLayout,
                             QPlainTextEdit, QDockWidget, QComboBox, QLabel, QFormLayout,
                             QGroupBox, QCheckBox, QGraphicsDropShadowEffect, QGraphicsObject,
                             QSizePolicy, QMessageBox)
from PyQt5.QtCore import Qt, QTimer, QPointF, QPropertyAnimation, pyqtProperty, QEasingCurve

# -----------------------
# Pacchetto RouMBLE
# -----------------------

class Packet:
    """Represents a data packet in the simulation, aligned with RouMBLE's structure."""
    def __init__(self, pkt_type, src, seq, hop_count=0, 
                 origin=None, dest=None, sink_id=None,
                 timestamp=0.0, payload=None,
                 ttl=64, path=None, rssi=None, lqi=None, flags=0):
        self.pkt_type = pkt_type
        self.src = src
        self.seq = seq
        self.hop_count = hop_count
        self.origin = origin if origin is not None else src
        self.dest = dest
        self.sink_id = sink_id
        self.timestamp = timestamp
        self.payload = payload if payload is not None else {}
        # RouMBLE/mesh extra fields
        self.ttl = ttl
        self.path = path if path is not None else []
        self.rssi = rssi
        self.lqi = lqi
        self.flags = flags

# -----------------------
# Logger
# -----------------------

class Logger:
    """Logs simulation events for display in the GUI."""
    def __init__(self):
        self.entries = []

    def log_event(self, time, evt, src, dst, msg="", pkt_type=None, origin_sink_id=None):
        dst_str = f"Node {dst}" if dst is not None and dst != -1 else "All"
        
        type_map = {
            'BOM': 'BOM',
            'PROXIMITY_ADV': 'SMS',
            'LIGHT_CMD': 'RMS',
            'Notification': 'RMS'
        }
        type_str = f"[{type_map.get(pkt_type, 'PKT')}]" if pkt_type else "      "
        
        from_str = f"{src:<3}"
        if pkt_type == 'BOM' and origin_sink_id is not None:
             from_str = f"{src:<3} (S:{origin_sink_id})"

        entry = f"[{time:7.2f}] {evt:<10} {type_str:<6}| From: {from_str:<10} | To: {dst_str:<8} | {msg}"
        if not self.entries or self.entries[-1] != entry:
            self.entries.append(entry)

# -----------------------
# Visualizzazione Pacchetti
# -----------------------

class PacketVisual(QGraphicsObject):
    """A QGraphicsObject to visualize a packet moving across the scene with enhanced visibility."""
    def __init__(self, start_pos, end_pos, color, text):
        super().__init__()
        self._pos = start_pos
        self.end_pos = end_pos
        self.color = color
        self.text = text
        self.setZValue(10)

        # Slower animation for better tracking
        self.anim = QPropertyAnimation(self, b'pos')
        self.anim.setStartValue(start_pos)
        self.anim.setEndValue(end_pos)
        self.anim.setDuration(900) # Increased from 700ms
        self.anim.setEasingCurve(QEasingCurve.InOutQuad)
        self.anim.finished.connect(self.on_finished)
        self.anim.start()

        # Add a "glow" effect to make the packet pop
        shadow = QGraphicsDropShadowEffect()
        shadow.setBlurRadius(15)
        shadow.setColor(self.color)
        shadow.setOffset(0, 0)
        self.setGraphicsEffect(shadow)

    def boundingRect(self):
        # Increased bounding rect to accommodate the glow effect
        return QPointF(-20, -20).toRect() | QPointF(20, 20).toRect()

    def paint(self, painter, option, widget):
        # Slightly larger ellipse
        painter.setPen(QPen(self.color, 2))
        painter.setBrush(self.color.lighter(150))
        painter.drawEllipse(QPointF(0, 0), 6, 6)
        
        # Larger, high-contrast text
        font = QFont("Segoe UI", 8, QFont.Bold)
        painter.setFont(font)
        painter.setPen(Qt.white)
        painter.drawText(8, 5, self.text)

    @pyqtProperty(QPointF)
    def pos(self):
        return self._pos

    @pos.setter
    def pos(self, value):
        self._pos = value
        self.setPos(value)

    def on_finished(self):
        if self.scene():
            self.scene().removeItem(self)

# -----------------------
# Nodo
# -----------------------

class Node:
    """Represents a node in the BLE mesh network, implementing RouMBLE logic."""
    COMM_RANGE = 40.0
    PROX_RANGE = 2.0
    MOVE_INTERVAL = 0.05
    MOVE_DIST = 0.01
    BOM_INTERVAL = 15.0
    TX_DELAY = 0.01
    RX_DELAY = 0.005
    MAX_HOPS = 15
    OFF_DELAY = 2.5

    def __init__(self, env, id, is_sink, is_mobile, pos, engine):
        self.env = env
        self.id = id
        self.is_sink = is_sink
        self.is_mobile = is_mobile
        self.x, self.y = pos
        self.engine = engine
        self.logger = engine.logger
        self.gui = None

        self.neighbors = []
        self.seen_packets = set()
        self.seq = 0
        self.light = False
        self.target = None
        self.routing_table = {}
        self.last_payload = None
        self.last_payload_from = None
        self.received_msgs = []

        # --- CAMPI AGGIUNTIVI ISPIRATI ALLA TESI ---
        self.mac_address = f"00:00:00:00:00:{id:02x}"  # MAC fittizio
        self.state = "idle"  # idle, active, sleep, ecc.
        self.message_buffer = []
        self.last_seen = {}  # dict: neighbor_id -> timestamp
        self.energy_level = 100.0  # percentuale
        self.parent_id = None
        self.is_active = True
        self.role = (
            "sink" if is_sink else
            "mobile" if is_mobile else
            "static"
        )
        self.ttl = 64  # Time To Live per i pacchetti generati
        self.path = []  # lista dei nodi attraversati (per debug/analisi)
        self.rssi = None  # valore RSSI ultimo pacchetto ricevuto (simulato)
        self.lqi = None   # valore LQI ultimo pacchetto ricevuto (simulato)
        self.flags = 0    # eventuali flag di controllo
        self.last_packet_timestamp = 0.0  # timestamp ultimo pacchetto ricevuto
        # -------------------------------------------

        if is_sink:
            env.process(self.bom_proc())
        if is_mobile:
            env.process(self.mobile_proc())

    def update_last_seen(self, neighbor_id):
        self.last_seen[neighbor_id] = self.env.now

    def update_energy(self, amount):
        self.energy_level -= amount
        if self.energy_level <= 0:
            self.energy_level = 0
            self.is_active = False
            self.state = "sleep"
            self.logger.log_event(self.env.now, 'EVENT', self.id, None, "Node depleted energy and is now inactive.")
            #bufferizza messaggi se il nodo è spento
            self.message_buffer.clear()  # svuota il buffer
    def set_parent(self, parent_id):
        self.parent_id = parent_id

    def bom_proc(self):
        while True:
            yield self.env.timeout(Node.BOM_INTERVAL * (1 + random.uniform(-0.1, 0.1)))
            self.seq += 1
            bom_payload = {'is_bom_marker': True}
            p = Packet('BOM', self.id, self.seq, hop_count=0, sink_id=self.id, 
                       timestamp=self.env.now, payload=bom_payload)
            self.logger.log_event(self.env.now, 'GENERATE', self.id, -1, "New Beacon", pkt_type='BOM', origin_sink_id=self.id)
            self.env.process(self.send_to_neighbors(p))

    def mobile_proc(self):
        while True:
            if self.target is None or math.hypot(self.target[0] - self.x, self.target[1] - self.y) < 0.1:
                self.target = self.engine.pick_random_perimeter_point()
            yield self.env.timeout(Node.MOVE_INTERVAL)
            self.move_towards_target()
            self.engine.update_neighbors()
            for n in self.engine.nodes:
                if not n.is_mobile and not n.is_sink:
                    dist = math.hypot(self.x - n.x, self.y - n.y)
                    if dist <= Node.PROX_RANGE and not n.light:
                        self.send_proximity_advertisement(n.id)
            # Dopo aver controllato tutti i nodi statici, spegni le luci solo se nessun mobile è in range
            for n in self.engine.nodes:
                if not n.is_mobile and not n.is_sink and n.light:
                    # Verifica se almeno un mobile è ancora in range
                    any_mobile_in_range = any(
                        math.hypot(m.x - n.x, m.y - n.y) <= Node.PROX_RANGE
                        for m in self.engine.nodes if m.is_mobile
                    )
                    if not any_mobile_in_range:
                        n.light = False
                        self.logger.log_event(self.env.now, 'EVENT', self.id, n.id, "Light OFF")

    def move_towards_target(self):
        dx, dy = self.target[0] - self.x, self.target[1] - self.y
        dist = math.hypot(dx, dy)
        step = min(Node.MOVE_DIST, dist)
        move_x = step * dx / dist if dist > 0 else 0
        move_y = step * dy / dist if dist > 0 else 0
        x1, y1, x2, y2 = self.engine.central_rect
        margin = 0.2
        next_x, next_y = self.x + move_x, self.y + move_y
        if (x1 - margin <= next_x <= x2 + margin) and (y1 - margin <= next_y <= y2 + margin):
            self.target = self.engine.pick_random_perimeter_point()
            return
        self.x, self.y = next_x, next_y

    def send_proximity_advertisement(self, static_node_id):
        best_route = self.get_best_route()
        if not best_route: return
        best_sink_id = best_route['sink_id']
        self.seq += 1
        p = Packet('PROXIMITY_ADV', self.id, self.seq, dest=static_node_id, sink_id=best_sink_id, timestamp=self.env.now)
        self.logger.log_event(self.env.now, 'GENERATE', self.id, best_sink_id, f"Proximity to {static_node_id}", pkt_type='PROXIMITY_ADV')
        self.env.process(self.send_to_neighbors(p))

    def delayed_light_off(self, node):
        yield self.env.timeout(Node.OFF_DELAY)
        if math.hypot(self.x - node.x, self.y - node.y) > Node.PROX_RANGE and node.light:
            node.light = False
            self.logger.log_event(self.env.now, 'EVENT', self.id, node.id, "Light OFF")

    def receive(self, p):
        yield self.env.timeout(Node.RX_DELAY)
        self.logger.log_event(self.env.now, 'RECEIVE', p.src, self.id, pkt_type=p.pkt_type, origin_sink_id=p.sink_id)
        self.received_msgs.append(f"[{self.env.now:.2f}] RECV {p.pkt_type} from {p.src} (orig sink: {p.sink_id})")
        if len(self.received_msgs) > 50: self.received_msgs.pop(0)
        packet_key = (p.origin, p.seq, p.pkt_type, p.dest)
        if packet_key in self.seen_packets: return
        self.seen_packets.add(packet_key)
        if len(self.seen_packets) > 200: self.seen_packets.pop()

        self.update_last_seen(p.src)
        self.last_packet_timestamp = self.env.now
        if hasattr(p, 'rssi') and p.rssi is not None:
            self.rssi = p.rssi
        if hasattr(p, 'lqi') and p.lqi is not None:
            self.lqi = p.lqi
        if hasattr(p, 'flags'):
            self.flags = p.flags
        # Aggiorna path (per debug/analisi)
        if hasattr(p, 'path'):
            if self.id not in p.path:
                p.path.append(self.id)
            self.path = list(p.path)
        # -------------------------------------------
        if p.payload.get('is_bom_marker', False):
            self.handle_bom(p)
        elif self.is_sink:
            self.handle_sink_forwarding(p)
        elif p.pkt_type == 'LIGHT_CMD' and p.dest == self.id:
            self.handle_light_cmd(p)
        elif p.pkt_type == 'Notification' and p.dest == self.id:
            self.handle_notification(p)
        else:
            self.forward_packet(p)

    def handle_bom(self, p):
        new_hop_count = p.hop_count + 1
        if new_hop_count > Node.MAX_HOPS: return
        if self.is_sink:
            other_node = self.engine.node_map.get(p.origin)
            if other_node and other_node.is_sink and p.origin != self.id:
                self.update_routing_table(p.sink_id, p.src, new_hop_count, p.seq)
            return
        room_midpoint = self.engine.width / 2
        designated_sink_id = 0 if self.x < room_midpoint else 1
        if p.sink_id != designated_sink_id: return
        if self.update_routing_table(p.sink_id, p.src, new_hop_count, p.seq):
            p_fwd = Packet('BOM', self.id, p.seq, hop_count=new_hop_count, sink_id=p.sink_id, timestamp=p.timestamp, payload=p.payload)
            self.env.process(self.send_to_neighbors(p_fwd))

    def update_routing_table(self, sink_id, pred_id, hops, seq):
        rt_for_sink = self.routing_table.get(sink_id, {'total_boms': 0, 'paths': {}})
        path_from_pred = rt_for_sink['paths'].get(pred_id)
        updated = False
        if path_from_pred is None:
            rt_for_sink['paths'][pred_id] = {'hops': hops, 'count': 1, 'seq': seq}
            updated = True
        elif hops <= path_from_pred['hops']:
            path_from_pred['hops'] = hops
            path_from_pred['count'] += 1
            path_from_pred['seq'] = seq
            updated = True
        if updated:
            rt_for_sink['total_boms'] += 1
            self.routing_table[sink_id] = rt_for_sink
            self.logger.log_event(self.env.now, 'RT_UPDATE', self.id, sink_id, f"Path via {pred_id}, {hops} hops")
        return updated

    def get_best_route(self, sink_id=None):
        best_route, best_score = None, -1
        sinks_to_check = [sink_id] if sink_id is not None else self.routing_table.keys()
        for sid in sinks_to_check:
            rt_for_sink = self.routing_table.get(sid)
            if not rt_for_sink or rt_for_sink['total_boms'] == 0: continue
            for pred_id, path_data in rt_for_sink['paths'].items():
                percentage = path_data['count'] / rt_for_sink['total_boms']
                score = (1 / path_data['hops']) + percentage 
                if score > best_score:
                    best_score = score
                    best_route = {'sink_id': sid, 'next_hop': pred_id, 'hops': path_data['hops']}
        return best_route

    def handle_sink_forwarding(self, p):
        dest_node = self.engine.node_map.get(p.dest)
        if not dest_node: return
        room_midpoint = self.engine.width / 2
        is_dest_in_my_half = (dest_node.x < room_midpoint) == (self.x < room_midpoint)
        if not is_dest_in_my_half:
            other_sink_id = 1 if self.id == 0 else 0
            best_route_to_other_sink = self.get_best_route(other_sink_id)
            if best_route_to_other_sink:
                self.forward_packet(p, force_next_hop=best_route_to_other_sink['next_hop'])
            return
        if p.pkt_type == 'PROXIMITY_ADV':
            self.seq += 1
            p_cmd = Packet('LIGHT_CMD', self.id, self.seq, origin=p.origin, dest=p.dest, sink_id=self.id, timestamp=self.env.now)
            self.logger.log_event(self.env.now, 'GENERATE', self.id, p.dest, "Light ON command", pkt_type='LIGHT_CMD')
            self.env.process(self.send_to_neighbors(p_cmd))
        elif p.pkt_type == 'Notification':
            self.env.process(self.send_to_neighbors(p))

    def handle_light_cmd(self, p):
        if not self.light:
            self.light = True
            self.logger.log_event(self.env.now, 'EVENT', self.id, p.origin, "Light ON")
            self.seq += 1
            payload = f"You are at exhibit #{self.id}."
            p_ack = Packet('Notification', self.id, self.seq, dest=p.origin, sink_id=p.sink_id, timestamp=self.env.now, payload={'text': payload})
            self.logger.log_event(self.env.now, 'GENERATE', self.id, p.origin, "Exhibit Notification", pkt_type='Notification')
            self.env.process(self.send_to_neighbors(p_ack))
            
    def handle_notification(self, p):
        text_payload = p.payload.get('text', '(empty payload)')
        self.last_payload = text_payload
        self.last_payload_from = p.origin
        # salva nel buffer messaggi ricevuti
        self.message_buffer.append({
            'from': p.origin,
            'payload': text_payload,
            'timestamp': self.env.now
        })
        # Limita la dimensione del buffer
        if len(self.message_buffer) > 20:
            self.message_buffer.pop(0)

    def forward_packet(self, p, force_next_hop=None):
        if p.hop_count >= Node.MAX_HOPS: 
            self.logger.log_event(self.env.now, "DROP", self.id, p.dest, "Max hops exceeded", pkt_type=p.pkt_type, origin_sink_id=p.sink_id)
            return
        next_hop_id = force_next_hop
        if not next_hop_id:
            best_route = self.get_best_route(p.sink_id)
            if not best_route: return
            next_hop_id = best_route['next_hop']
        p_fwd = Packet(p.pkt_type, self.id, p.seq, p.hop_count + 1, p.origin, p.dest, p.sink_id, p.timestamp, p.payload)
        for nb in self.neighbors:
            if nb.id == next_hop_id:
                self.send_packet(p_fwd, nb)
                return

    def send_to_neighbors(self, p):
        yield self.env.timeout(Node.TX_DELAY)
        for nb in self.neighbors:
            p_copy = Packet(p.pkt_type, self.id, p.seq, p.hop_count, p.origin, p.dest, p.sink_id, p.timestamp, p.payload)
            self.send_packet(p_copy, nb)

    def send_packet(self, packet, dest_node):
        # Simula RSSI e LQI (valori random per esempio, in un vero sistema sarebbero misurati)
        packet.rssi = random.randint(-90, -30)  # dBm tipici BLE
        packet.lqi = random.randint(50, 255)    # LQI tipico
        packet.flags = self.flags
        # Aggiorna path
        if hasattr(packet, 'path'):
            if self.id not in packet.path:
                packet.path.append(self.id)
        # -------------------------------------------
        self.logger.log_event(self.env.now, 'SEND', self.id, dest_node.id, pkt_type=packet.pkt_type, origin_sink_id=packet.sink_id)
        if self.gui and self.gui.chk_show_packets.isChecked():
            start_pos = QPointF(self.x * 60, self.y * 60)
            end_pos = QPointF(dest_node.x * 60, dest_node.y * 60)
            pkt_map = {
                'BOM': ('BOM', QColor("#00a8ff")),
                'PROXIMITY_ADV': ('SMS', self.gui.COLOR_MOBILE),
                'LIGHT_CMD': ('RMS', self.gui.COLOR_SINK),
                'Notification': ('RMS', self.gui.COLOR_STATIC)
            }
            display_text, color = pkt_map.get(packet.pkt_type, ('PKT', Qt.white))
            packet_visual = PacketVisual(start_pos, end_pos, color, display_text)
            self.gui.scene.addItem(packet_visual)
        self.env.process(dest_node.receive(packet))

# -----------------------
# Simulation Engine
# -----------------------

class SimulationEngine:
    def __init__(self, width=16, height=10, num_luci=13, num_mobile=4):
        self.env = simpy.Environment()
        self.logger = Logger()
        self.width = width
        self.height = height
        self.central_rect = (width*0.35, height*0.35, width*0.65, height*0.65)
        self.nodes = []
        self.node_map = {}
        self.gui = None
        self.setup_nodes(num_luci, num_mobile)
        self.update_neighbors()

    def setup_nodes(self, num_static, num_mobile):
        idx = 0
        cx = self.width / 2
        cy = self.height / 2
        sink1_pos = (self.central_rect[0] + 1.5, cy)
        sink2_pos = (self.central_rect[2] - 1.5, cy)
        self.sink1 = Node(self.env, idx, True, False, sink1_pos, self); self.nodes.append(self.sink1); self.node_map[idx] = self.sink1; idx+=1
        self.sink2 = Node(self.env, idx, True, False, sink2_pos, self); self.nodes.append(self.sink2); self.node_map[idx] = self.sink2; idx+=1
        
        margin = 0.5
        positions = [ (cx, cy) ]
        num_static_on_walls = num_static - 1
        if num_static_on_walls > 0:
            per_wall = num_static_on_walls // 4
            rem = num_static_on_walls % 4
            walls = [per_wall] * 4
            for i in range(rem): walls[i] += 1
            if walls[0] > 0:
                for i in range(walls[0]): positions.append((margin + i * (self.width - 2*margin)/(walls[0]-1 if walls[0]>1 else 1), margin))
            if walls[1] > 0:
                for i in range(walls[1]): positions.append((self.width - margin, margin + i * (self.height - 2*margin)/(walls[1]-1 if walls[1]>1 else 1)))
            if walls[2] > 0:
                for i in range(walls[2]): positions.append((self.width - margin - i * (self.width - 2*margin)/(walls[2]-1 if walls[2]>1 else 1), self.height-margin))
            if walls[3] > 0:
                for i in range(walls[3]): positions.append((margin, self.height - margin - i * (self.height - 2*margin)/(walls[3]-1 if walls[3]>1 else 1)))
        for i, pos in enumerate(positions):
             if i < num_static:
                node = Node(self.env, idx, False, False, pos, self); self.nodes.append(node); self.node_map[idx]=node; idx+=1
        for _ in range(num_mobile):
            pos = self.pick_random_perimeter_point()
            node = Node(self.env, idx, False, True, pos, self); self.nodes.append(node); self.node_map[idx]=node; idx+=1

    def update_neighbors(self):
        for n in self.nodes: n.neighbors.clear()
        for n1 in self.nodes:
            for n2 in self.nodes:
                if n1 == n2: continue
                dist = math.hypot(n1.x - n2.x, n1.y - n2.y)
                if dist <= Node.COMM_RANGE:
                    if n1.is_mobile and n2.is_sink:
                        n1.neighbors.append(n2); n2.neighbors.append(n1)
                    elif not n1.is_mobile and not n2.is_mobile:
                        n1.neighbors.append(n2); n2.neighbors.append(n1)

    def pick_random_perimeter_point(self):
        w, h, m = self.width, self.height, 1.0 
        side = random.choice(['top', 'bottom', 'left', 'right'])
        if side == 'top': return (random.uniform(m, w - m), m)
        if side == 'bottom': return (random.uniform(m, w - m), h - m)
        if side == 'left': return (m, random.uniform(m, h - m))
        return (w - m, random.uniform(m, h - m))

    def step(self, dt=0.1): self.env.run(until=self.env.now + dt)

# -----------------------
# GUI
# -----------------------

class MainWindow(QMainWindow):
    COLOR_BG = QColor("#2c3e50")
    COLOR_VIEW_BG = QColor("#34495e")
    COLOR_CENTRAL_BG = QColor("#2c3e50")
    COLOR_TEXT = QColor("#ecf0f1")
    COLOR_ACCENT = QColor("#3498db")
    COLOR_SINK = QColor("#e67e22")
    COLOR_MOBILE = QColor("#9b59b6")
    COLOR_STATIC = QColor("#1abc9c")
    COLOR_LIGHT_ON = QColor("#f1c40f")
    
    def __init__(self, engine):
        super().__init__()
        self.engine = engine
        self.setWindowTitle("RouMBLE Protocol Simulation for Smart Environments")
        self.resize(1600, 900)
        self.setFont(QFont("Segoe UI", 10))
        self.setup_palette()
        self.setup_ui()

        for node in self.engine.nodes:
            node.gui = self

        self.timer = QTimer()
        self.timer.timeout.connect(self.update_simulation)
        self.draw_network()
        self.update_displays()

    def setup_palette(self):
        palette = QPalette()
        palette.setColor(QPalette.Window, self.COLOR_BG)
        palette.setColor(QPalette.WindowText, self.COLOR_TEXT)
        palette.setColor(QPalette.Base, QColor("#222"))
        palette.setColor(QPalette.Text, self.COLOR_TEXT)
        palette.setColor(QPalette.Button, self.COLOR_BG)
        palette.setColor(QPalette.ButtonText, self.COLOR_TEXT)
        palette.setColor(QPalette.Highlight, self.COLOR_ACCENT)
        palette.setColor(QPalette.HighlightedText, Qt.black)
        self.setPalette(palette)

    def setup_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        layout = QHBoxLayout(central)
        self.scene = QGraphicsScene(0, 0, self.engine.width * 60, self.engine.height * 60)
        self.view = QGraphicsView(self.scene)
        self.view.setRenderHint(QPainter.Antialiasing)
        self.view.setBackgroundBrush(QBrush(self.COLOR_VIEW_BG))
        self.view.setStyleSheet("border: 0px;")
        layout.addWidget(self.view, 3)
        side_panel = QWidget()
        side_layout = QVBoxLayout(side_panel)
        side_layout.setContentsMargins(10, 10, 10, 20)  # Add margins to avoid overlap
        layout.addWidget(side_panel, 1)

        control_group = QGroupBox("Simulation Controls")
        control_layout = QVBoxLayout(control_group)
        control_layout.setContentsMargins(10, 20, 10, 10)  # Top margin for title
        self.btn_start = QPushButton("▶ Start Simulation")
        self.btn_start.setCheckable(True)
        self.btn_start.clicked.connect(self.toggle_simulation)
        self.chk_show_connections = QCheckBox("Show Connections")
        self.chk_show_connections.setChecked(False)
        self.chk_show_connections.stateChanged.connect(self.draw_network)
        self.chk_show_packets = QCheckBox("Show Packets")
        self.chk_show_packets.setChecked(True)
        control_layout.addWidget(self.btn_start)
        control_layout.addWidget(self.chk_show_connections)
        control_layout.addWidget(self.chk_show_packets)
        side_layout.addWidget(control_group)
        side_layout.addSpacing(10)

        self.payload_group = QGroupBox("Mobile Node Inspector")
        self.payload_group.mousePressEvent = lambda event: self.show_popup("Mobile Node Inspector", self.get_mobile_node_info())
        payload_layout = QFormLayout(self.payload_group)
        payload_layout.setContentsMargins(10, 20, 10, 10)
        self.mobile_selector = QComboBox()
        for node in self.engine.nodes:
            if node.is_mobile: self.mobile_selector.addItem(f"Mobile Node {node.id}", node.id)
        self.mobile_selector.currentIndexChanged.connect(self.update_displays)
        self.payload_display = QPlainTextEdit("No payload received yet.")
        self.payload_display.setReadOnly(True)
        self.payload_display.setFont(QFont("Segoe UI", 10))
        self.payload_display.setMinimumWidth(220)
        self.payload_display.setMaximumHeight(120)
        self.payload_display.setVerticalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        payload_layout.addRow("Select Mobile:", self.mobile_selector)
        payload_layout.addRow(self.payload_display)
        side_layout.addWidget(self.payload_group)
        side_layout.addSpacing(10)

        self.routing_group = QGroupBox("Node Routing Table")
        self.routing_group.mousePressEvent = lambda event: self.show_popup("Node Routing Table", self.routing_table_display.toPlainText())
        routing_layout = QFormLayout(self.routing_group)
        routing_layout.setContentsMargins(10, 20, 10, 10)
        self.node_selector = QComboBox()
        for node in self.engine.nodes:
            type_str = "Sink" if node.is_sink else "Mobile" if node.is_mobile else "Light"
            self.node_selector.addItem(f"{type_str} Node {node.id}", node.id)
        self.node_selector.currentIndexChanged.connect(self.update_displays)
        self.routing_table_display = QPlainTextEdit()
        self.routing_table_display.setReadOnly(True)
        self.routing_table_display.setFont(QFont("Consolas", 9))
        routing_layout.addRow("Select Node:", self.node_selector)
        routing_layout.addRow(self.routing_table_display)
        side_layout.addWidget(self.routing_group)
        side_layout.addSpacing(10)

        self.msg_group = QGroupBox("Node Message Log")
        self.msg_group.mousePressEvent = lambda event: self.show_popup("Node Message Log", self.msg_display.toPlainText())
        msg_layout = QFormLayout(self.msg_group)
        msg_layout.setContentsMargins(10, 20, 10, 10)
        self.msg_node_selector = QComboBox()
        for node in self.engine.nodes:
            type_str = "Sink" if node.is_sink else "Mobile" if node.is_mobile else "Light"
            self.msg_node_selector.addItem(f"{type_str} Node {node.id}", node.id)
        self.msg_node_selector.currentIndexChanged.connect(self.update_displays)
        self.msg_display = QPlainTextEdit()
        self.msg_display.setReadOnly(True)
        self.msg_display.setFont(QFont("Consolas", 9))
        msg_layout.addRow("Select Node:", self.msg_node_selector)
        msg_layout.addRow(self.msg_display)
        side_layout.addWidget(self.msg_group)
        side_layout.addStretch()

        self.log = QPlainTextEdit()
        self.log.setReadOnly(True)
        self.log.setFont(QFont("Consolas", 9))
        dock = QDockWidget("Global Event Log", self)
        dock.setWidget(self.log)
        self.addDockWidget(Qt.BottomDockWidgetArea, dock)
        self.apply_stylesheets()

    def apply_stylesheets(self):
        self.setStyleSheet("""
            QMainWindow, QWidget { background-color: #2c3e50; }
            QGroupBox { font-weight: bold; border: 1px solid #566573; border-radius: 5px; margin-top: 1ex; }
            QGroupBox::title { subcontrol-origin: margin; subcontrol-position: top center; padding: 0 3px; color: #3498db; }
            QPushButton { background-color: #566573; border: none; padding: 8px; border-radius: 4px; }
            QPushButton:hover { background-color: #7D8A97; }
            QPushButton:checked { background-color: #e74c3c; font-weight: bold; }
            QComboBox, QPlainTextEdit, QLabel { background-color: #2c3e50; border: 1px solid #566573; border-radius: 4px; padding: 4px; }
            QComboBox::drop-down { border-left: 1px solid #566573; }
            QDockWidget { font-weight: bold; color: #3498db; }
            QScrollBar:vertical { border: none; background: #2c3e50; width: 10px; }
            QScrollBar::handle:vertical { background: #566573; min-height: 20px; border-radius: 5px; }
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0px; }
        """)

    def toggle_simulation(self, checked):
        if checked:
            self.btn_start.setText("❚❚ Pause Simulation")
            self.timer.start(50)
        else:
            self.btn_start.setText("▶ Start Simulation")
            self.timer.stop()

    def update_simulation(self):
        self.engine.step()
        self.draw_network()
        self.update_displays() 

    def update_displays(self):
        mobile_id = self.mobile_selector.currentData()
        if mobile_id is not None:
            mobile_node = self.engine.node_map.get(mobile_id)
            if mobile_node:
                info = (
                    f"ID: {mobile_node.id}\n"
                    f"MAC: {mobile_node.mac_address}\n"
                    f"Ruolo: {mobile_node.role}\n"
                    f"Energia: {mobile_node.energy_level:.1f}%\n"
                    f"Stato: {mobile_node.state}\n"
                    f"Parent: {mobile_node.parent_id if mobile_node.parent_id is not None else '-'}\n"
                    f"Ultimo RSSI: {mobile_node.rssi if mobile_node.rssi is not None else '-'}\n"
                    f"Ultimo LQI: {mobile_node.lqi if mobile_node.lqi is not None else '-'}\n"
                    f"Ultimo Payload: {mobile_node.last_payload if mobile_node.last_payload else 'No payload received yet.'}\n"
                )
                self.payload_display.setPlainText(info)
            else:
                self.payload_display.setPlainText("No mobile node selected.")
        node_id = self.node_selector.currentData()
        if node_id is not None:
            node = self.engine.node_map.get(node_id)
            if node:
                table_str = "SINK | NEXT HOP | HOPS | BOMS RECV (%)\n"
                table_str += "-----+----------+------+--------------\n"
                if node.routing_table:
                    for sink_id, data in sorted(node.routing_table.items()):
                        total_boms = data['total_boms']
                        if total_boms > 0:
                            for pred_id, path in sorted(data['paths'].items(), key=lambda item: item[1]['hops']):
                                percentage = (path['count'] / total_boms) * 100
                                table_str += f" {sink_id:<4}| {pred_id:<8} | {path['hops']:<4} | {path['count']}/{total_boms} ({percentage:.0f}%)\n"
                else:
                    table_str += "(No routes established)\n"
                self.routing_table_display.setPlainText(table_str)
        self.update_text_panel(self.msg_display, self.msg_node_selector)
        self.update_text_panel(self.log)

    def update_text_panel(self, panel, selector=None):
        bar = panel.verticalScrollBar()
        at_bottom = bar.value() >= bar.maximum() - 10
        panel.clear()
        content = []
        if selector:
            node_id = selector.currentData()
            if node_id is not None:
                node = self.engine.node_map.get(node_id)
                if node: content = node.received_msgs
        else:
            content = self.engine.logger.entries[-200:]
        panel.setPlainText("\n".join(content))
        if at_bottom: bar.setValue(bar.maximum())

    def draw_network(self):
        # Optimization: only remove dynamic items (packets) if we are not redrawing the whole scene
        for item in self.scene.items():
            if isinstance(item, PacketVisual):
                self.scene.removeItem(item)
        
        # Redraw static elements only if needed
        if not hasattr(self, 'static_elements_drawn') or self.static_elements_drawn is False:
            self.draw_static_elements()
            self.static_elements_drawn = True

        # Always update dynamic elements (nodes)
        self.draw_dynamic_elements()

    def draw_static_elements(self):
        S = 60
        self.scene.addRect(0, 0, self.engine.width*S, self.engine.height*S, QPen(self.COLOR_BG, 4))
        x1, y1, x2, y2 = self.engine.central_rect
        self.scene.addRect(x1*S, y1*S, (x2-x1)*S, (y2-y1)*S, QPen(self.COLOR_BG, 2), QBrush(self.COLOR_CENTRAL_BG))
        mid_x = self.engine.width / 2 * S
        pen = QPen(self.COLOR_ACCENT, 1, Qt.DashLine)
        self.scene.addLine(mid_x, 0, mid_x, self.engine.height*S, pen)

    def draw_dynamic_elements(self):
        S = 60
        # Remove old node graphics before redrawing
        for item in self.scene.items():
            if not isinstance(item, PacketVisual) and item.data(0) == 'node_item':
                self.scene.removeItem(item)

        if self.chk_show_connections.isChecked():
            pen = QPen(QColor(255, 255, 255, 40), 1, Qt.DashLine)
            for n1 in self.engine.nodes:
                for n2 in n1.neighbors: 
                    line = self.scene.addLine(n1.x*S, n1.y*S, n2.x*S, n2.y*S, pen)
                    line.setData(0, 'node_item') # Mark as a dynamic item

        for n in self.engine.nodes:
            px, py = n.x * S, n.y * S
            r = 8 
            if n.is_sink: base_color = self.COLOR_SINK
            elif n.is_mobile: base_color = self.COLOR_MOBILE
            else: base_color = self.COLOR_STATIC
            if n.light:
                glow_color = QColor(self.COLOR_LIGHT_ON)
                glow_radius = 50
                glow_gradient = QRadialGradient(px, py, glow_radius)
                glow_gradient.setColorAt(0, glow_color.lighter(150))
                glow_gradient.setColorAt(0.5, glow_color)
                glow_gradient.setColorAt(1, QColor(0,0,0,0))
                glow_ellipse = self.scene.addEllipse(px - glow_radius, py - glow_radius, 2*glow_radius, 2*glow_radius, QPen(Qt.NoPen), QBrush(glow_gradient))
                glow_ellipse.setData(0, 'node_item')
            pen = QPen(self.COLOR_BG, 1)
            if n.light: pen = QPen(self.COLOR_LIGHT_ON, 2)
            gradient = QRadialGradient(px - r*0.3, py - r*0.3, r*2)
            gradient.setColorAt(0, base_color.lighter(130))
            gradient.setColorAt(1, base_color)
            shadow = QGraphicsDropShadowEffect()
            shadow.setBlurRadius(15)
            shadow.setColor(QColor(0, 0, 0, 150))
            shadow.setOffset(2, 2)
            node_ellipse = self.scene.addEllipse(px - r, py - r, 2*r, 2*r, pen, QBrush(gradient))
            node_ellipse.setGraphicsEffect(shadow)
            node_ellipse.setData(0, 'node_item')
            text = self.scene.addText(str(n.id))
            text.setDefaultTextColor(Qt.white if not n.light else Qt.black)
            text.setFont(QFont("Segoe UI", 8, QFont.Bold))
            text_rect = text.boundingRect()
            text.setPos(px - text_rect.width() / 2, py - text_rect.height() / 2)
            text.setData(0, 'node_item')

    def show_popup(self, title, text):
        # Make the popup scrollable for long content (e.g., Node Message Log)
        from PyQt5.QtWidgets import QDialog, QVBoxLayout, QLabel, QPlainTextEdit, QPushButton

        dialog = QDialog(self)
        dialog.setWindowTitle(title)
        dialog.setMinimumSize(400, 300)

        layout = QVBoxLayout(dialog)
        if title == "Node Message Log":
            text_edit = QPlainTextEdit()
            text_edit.setReadOnly(True)
            text_edit.setPlainText(text if text else "(No data)")
            layout.addWidget(text_edit)
        else:
            label = QLabel(text if text else "(No data)")
            label.setTextInteractionFlags(Qt.TextSelectableByMouse)
            label.setWordWrap(True)
            layout.addWidget(label)

        btn = QPushButton("OK")
        btn.clicked.connect(dialog.accept)
        layout.addWidget(btn)
        dialog.exec_()

    def get_mobile_node_info(self):
        mobile_id = self.mobile_selector.currentData()
        if mobile_id is not None:
            mobile_node = self.engine.node_map.get(mobile_id)
            if mobile_node:
                info = (
                    f"ID: {mobile_node.id}\n"
                    f"MAC: {mobile_node.mac_address}\n"
                    f"Ruolo: {mobile_node.role}\n"
                    f"Energia: {mobile_node.energy_level:.1f}%\n"
                    f"Stato: {mobile_node.state}\n"
                    f"Parent: {mobile_node.parent_id if mobile_node.parent_id is not None else '-'}\n"
                    f"Ultimo RSSI: {mobile_node.rssi if mobile_node.rssi is not None else '-'}\n"
                    f"Ultimo LQI: {mobile_node.lqi if mobile_node.lqi is not None else '-'}\n"
                    f"Ultimo Payload: {mobile_node.last_payload if mobile_node.last_payload else 'No payload received yet.'}\n"
                )
                return info
        return "No mobile node selected."

if __name__ == "__main__":
    app = QApplication(sys.argv)
    eng = SimulationEngine()
    w = MainWindow(eng)
    eng.gui = w
    w.show()
    sys.exit(app.exec_())
