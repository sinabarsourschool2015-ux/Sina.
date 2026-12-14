'use strict';
const path = require('path');
const http = require('http');
const express = require('express');
const { Server } = require('socket.io');

const PORT = process.env.PORT || 3000;
const MAX_PLAYERS = 20, TICK_MS = 50;
const MAX_SPEED = 9, MAG = 30;
const RELOAD_MS = 1500, FIRE_MS = 105;
const RESPAWN_MS = 3000, PROTECT_MS = 2000;
const DMG_BODY = 20, DMG_HEAD = 50, BOUND = 31;

const COLORS = ['#e6194b','#3cb44b','#ffe119','#4363d8','#f58231','#911eb4','#46f0f0','#f032e6','#bcf60c','#fabebe',
  '#008080','#e6beff','#9a6324','#fffac8','#ff6f61','#aaffc3','#808000','#ffd8b1','#7f7fff','#a9a9a9'];

const MAP = [
  [0,-32,64,6,1,0x3b4650],[0,32,64,6,1,0x3b4650],[-32,0,1,6,64,0x3b4650],[32,0,1,6,64,0x3b4650],
  [-8,-6,4,2.2,4,0x5b6a4a],[9,-10,5,3,2,0x56606a],[-14,8,2,3,7,0x56606a],[12,9,4,2,4,0x5b6a4a],
  [0,12,6,1.6,2,0x56606a],[-20,-18,3,3,3,0x56606a],[19,-22,6,2.4,2,0x5b6a4a],[-3,-20,2,2,6,0x56606a],
  [24,2,2,3,5,0x56606a],[-25,22,5,2,3,0x5b6a4a],[5,24,3,3,3,0x56606a],[-6,2,1.6,1.6,1.6,0x5b6a4a],
  [-18,-4,2,2,2,0x56606a],[16,-6,2,2.5,2,0x5b6a4a],[-10,-26,4,2,2,0x56606a],[10,18,2,2,5,0x5b6a4a]
].map(([x, z, w, h, d, c]) => ({ x, z, w, h, d, c }));
const boxes = MAP.map(b => ({ x0: b.x - b.w / 2, x1: b.x + b.w / 2, z0: b.z - b.d / 2, z1: b.z + b.d / 2, h: b.h }));
const SPAWNS = [[-26,-26],[26,-26],[-26,26],[26,26],[0,-27],[0,27],[-27,0],[27,0],[-14,-14],[14,14],[-14,14],[14,-14]];

const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const r2 = v => Math.round(v * 100) / 100;
const norm = s => String(s == null ? '' : s)
  .replace(/[۰-۹]/g, c => '۰۱۲۳۴۵۶۷۸۹'.indexOf(c))
  .replace(/[٠-٩]/g, c => '٠١٢٣٤٥٦٧٨٩'.indexOf(c)).trim();

function push(p, r) {
  for (const b of boxes) {
    const cx = clamp(p.x, b.x0, b.x1), cz = clamp(p.z, b.z0, b.z1);
    let dx = p.x - cx, dz = p.z - cz, d2 = dx * dx + dz * dz;
    if (d2 < r * r) {
      if (d2 < 1e-6) { dx = 1; dz = 0; d2 = 1; }
      const d = Math.sqrt(d2); p.x = cx + dx / d * r; p.z = cz + dz / d * r;
    }
  }
}

function rayBox(o, d, lo, hi) {
  let tmin = 0, tmax = Infinity;
  for (let i = 0; i < 3; i++) {
    if (Math.abs(d[i]) < 1e-9) { if (o[i] < lo[i] || o[i] > hi[i]) return Infinity; }
    else {
      let t1 = (lo[i] - o[i]) / d[i], t2 = (hi[i] - o[i]) / d[i];
      if (t1 > t2) { const t = t1; t1 = t2; t2 = t; }
      tmin = Math.max(tmin, t1); tmax = Math.min(tmax, t2);
      if (tmin > tmax) return Infinity;
    }
  }
  return tmin;
}

function posAt(p, t) {
  const h = p.hist, n = h.length;
  if (!n || t >= h[n - 1].t) return { x: p.x, z: p.z };
  if (t <= h[0].t) return h[0];
  for (let i = 1; i < n; i++) {
    if (h[i].t >= t) {
      const a = h[i - 1], b = h[i], k = (t - a.t) / (b.t - a.t || 1);
      return { x: a.x + (b.x - a.x) * k, z: a.z + (b.z - a.z) * k };
    }
  }
  return { x: p.x, z: p.z };
}

const app = express();
app.use(express.static(path.join(__dirname, 'public')));
app.get('/health', (q, r) => r.send('ok'));
const server = http.createServer(app);
const io = new Server(server, { cors: { origin: '*' }, pingInterval: 10000, pingTimeout: 15000 });

const rooms = new Map();

const pub = p => ({ id: p.id, name: p.name, color: p.color, x: p.x, z: p.z, yaw: p.yaw, pitch: p.pitch, hp: p.hp, alive: p.alive });
const boardOf = room => [...room.players.values()].map(p => ({ id: p.id, name: p.name, color: p.color, score: p.score, kills: p.kills, deaths: p.deaths }));
const sendBoard = room => io.to(room.code).emit('board', boardOf(room));
const sys = (room, text) => io.to(room.code).emit('sys', text);
const sendAmmo = p => io.to(p.id).emit('ammo', { mag: p.mag, rel: p.reloadAt ? 1 : 0 });

function genCode() {
  let c;
  do { c = String(100000 + Math.floor(Math.random() * 900000)); } while (rooms.has(c));
  return c;
}

function pickSpawn(room) {
  let best = SPAWNS[0], bd = -1;
  for (const s of SPAWNS) {
    let md = Infinity;
    for (const o of room.players.values()) if (o.alive) md = Math.min(md, Math.hypot(o.x - s[0], o.z - s[1]));
    const sc = (md === Infinity ? 100 : md) + Math.random() * 5;
    if (sc > bd) { bd = sc; best = s; }
  }
  return { x: best[0], z: best[1] };
}

function startReload(p) {
  if (p.reloadAt || p.mag >= MAG || !p.alive) return;
  p.reloadAt = Date.now() + RELOAD_MS; sendAmmo(p);
}

function kill(room, killer, victim, head) {
  victim.alive = false; victim.deaths++; victim.reloadAt = 0;
  killer.score += head ? 150 : 100; killer.kills++;
  sys(room, `${killer.name} ${head ? '🎯 ' : ''}${victim.name} را حذف کرد`);
  io.to(victim.id).emit('died', { by: killer.name, ms: RESPAWN_MS });
  sendBoard(room);
  victim.timer = setTimeout(() => {
    if (!room.players.has(victim.id)) return;
    const s = pickSpawn(room);
    Object.assign(victim, { x: s.x, z: s.z, yaw: Math.atan2(s.x, s.z), pitch: 0, hp: 100, mag: MAG, reloadAt: 0,
      alive: true, protectUntil: Date.now() + PROTECT_MS, lastMove: Date.now(), hist: [] });
    io.to(victim.id).emit('respawn', { x: s.x, z: s.z, yaw: victim.yaw });
    sendAmmo(victim);
  }, RESPAWN_MS);
}

function handleShoot(room, p, s) {
  const now = Date.now();
  if (!p.alive || p.reloadAt || now < p.cool) return;
  if (p.mag <= 0) { startReload(p); return; }
  const yaw = +s.yaw; let pitch = +s.pitch;
  if (!isFinite(yaw) || !isFinite(pitch)) return;
  pitch = clamp(pitch, -1.4, 1.4);
  p.mag--; p.cool = now + FIRE_MS; sendAmmo(p);
  if (p.mag === 0) startReload(p);

  const cp = Math.cos(pitch), d = [-Math.sin(yaw) * cp, Math.sin(pitch), -Math.cos(yaw) * cp];
  let ox = p.x, oz = p.z;
  if (isFinite(s.x) && isFinite(s.z) && Math.hypot(s.x - p.x, s.z - p.z) < 2) { ox = s.x; oz = s.z; }
  const o = [ox, 1.6, oz];
  const tt = now - clamp(+s.rtt || 0, 0, 300) / 2 - 100;

  let hitT = 80;
  for (const b of boxes) { const t = rayBox(o, d, [b.x0, 0, b.z0], [b.x1, b.h, b.z1]); if (t < hitT) hitT = t; }
  let target = null, head = false;
  for (const q of room.players.values()) {
    if (q === p || !q.alive) continue;
    const ps = posAt(q, tt);
    const tb = rayBox(o, d, [ps.x - .4, 0, ps.z - .4], [ps.x + .4, 1.55, ps.z + .4]);
    const th = rayBox(o, d, [ps.x - .22, 1.55, ps.z - .22], [ps.x + .22, 1.95, ps.z + .22]);
    if (tb < hitT) { hitT = tb; target = q; head = false; }
    if (th < hitT) { hitT = th; target = q; head = true; }
  }
  io.to(room.code).emit('shot', { id: p.id,
    a: [r2(o[0] + d[0] * .6), r2(o[1] - .15 + d[1] * .6), r2(o[2] + d[2] * .6)],
    b: [r2(o[0] + d[0] * hitT), r2(o[1] + d[1] * hitT), r2(o[2] + d[2] * hitT)] });
  if (target && now >= target.protectUntil) {
    target.hp = Math.max(0, target.hp - (head ? DMG_HEAD : DMG_BODY));
    io.to(room.code).emit('hit', { s: p.id, t: target.id, hp: target.hp, head });
    if (target.hp <= 0) kill(room, p, target, head);
  }
}

io.on('connection', socket => {
  let room = null, p = null;

  socket.on('join', (d, ack) => {
    if (typeof ack !== 'function') return;
    if (room) return ack({ ok: false, error: 'قبلاً وارد اتاق شده‌اید' });
    d = d || {};
    const name = String(d.name || '').replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 16) || 'بازیکن' + Math.floor(Math.random() * 900 + 100);
    let code = norm(d.code);
    if (code === '') code = genCode();
    else if (!/^\d{6}$/.test(code)) return ack({ ok: false, error: 'کد اتاق باید ۶ رقم باشد' });
    let r = rooms.get(code);
    if (!r) { r = { code, players: new Map() }; rooms.set(code, r); }
    if (r.players.size >= MAX_PLAYERS) return ack({ ok: false, error: 'اتاق پر است (حداکثر ۲۰ نفر)' });

    const used = new Set([...r.players.values()].map(o => o.color));
    const sp = pickSpawn(r), now = Date.now();
    p = { id: socket.id, name, color: COLORS.find(c => !used.has(c)) || COLORS[0], x: sp.x, z: sp.z, yaw: Math.atan2(sp.x, sp.z), pitch: 0,
      hp: 100, score: 0, kills: 0, deaths: 0, mag: MAG, reloadAt: 0, cool: 0, alive: true, protectUntil: now + PROTECT_MS,
      lastMove: now, lastState: 0, hist: [], timer: null };
    room = r; socket.join(code); r.players.set(p.id, p);
    ack({ ok: true, id: p.id, code, map: MAP, you: pub(p), players: [...r.players.values()].filter(o => o !== p).map(pub), board: boardOf(r) });
    socket.to(code).emit('pjoin', pub(p));
    sys(r, `${name} وارد شد`); sendBoard(r);
  });

  socket.on('state', s => {
    if (!p || !p.alive || !s) return;
    const now = Date.now();
    if (now - p.lastState < 25) return;
    p.lastState = now;
    if (![s.x, s.z, s.yaw, s.pitch].every(Number.isFinite)) return;
    const dt = Math.min(.5, (now - p.lastMove) / 1000); p.lastMove = now;
    const q = { x: clamp(s.x, -BOUND, BOUND), z: clamp(s.z, -BOUND, BOUND) };
    const dx = q.x - p.x, dz = q.z - p.z, dist = Math.hypot(dx, dz), allow = MAX_SPEED * dt + .6;
    let bad = false;
    if (dist > allow) { const k = allow / dist; q.x = p.x + dx * k; q.z = p.z + dz * k; bad = true; }
    const bx = q.x, bz = q.z; push(q, .4);
    if (Math.hypot(q.x - bx, q.z - bz) > .05) bad = true;
    p.x = q.x; p.z = q.z; p.yaw = s.yaw; p.pitch = clamp(s.pitch, -1.4, 1.4);
    p.hist.push({ t: now, x: p.x, z: p.z });
    while (p.hist.length && now - p.hist[0].t > 1000) p.hist.shift();
    if (bad) socket.emit('correct', { x: p.x, z: p.z });
  });

  socket.on('shoot', s => { if (p && s) handleShoot(room, p, s); });
  socket.on('reload', () => { if (p) startReload(p); });
  socket.on('p', (t, cb) => { if (typeof cb === 'function') cb(t); });

  socket.on('disconnect', () => {
    if (!room || !p) return;
    clearTimeout(p.timer);
    room.players.delete(p.id);
    io.to(room.code).emit('pleave', p.id);
    if (room.players.size === 0) rooms.delete(room.code);
    else { sys(room, `${p.name} خارج شد`); sendBoard(room); }
  });
});

setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    const arr = [];
    for (const p of room.players.values()) {
      if (p.reloadAt && now >= p.reloadAt) { p.reloadAt = 0; p.mag = MAG; sendAmmo(p); }
      arr.push([p.id, r2(p.x), r2(p.z), r2(p.yaw), r2(p.pitch), p.hp, p.alive ? 1 : 0]);
    }
    io.to(room.code).emit('snap', { t: now, p: arr });
  }
}, TICK_MS);

server.listen(PORT, () => console.log('Server listening on port ' + PORT));
