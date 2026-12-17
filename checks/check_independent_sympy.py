"""Independent symbolic and high precision audit of the numerical proof.

Read only the paper and the two plain-text reports. Reintegrate the
kernels, recalculate the local budgets and compare every endpoint.
Generate prime class bits by norm representation, independently of
the character calculation. No executable verifier code is imported.
"""
import json
from pathlib import Path
import re
import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Q

mp.mp.dps = 80
FAILURES = []


def ok(cond, label):
    status = "OK" if cond else "FAIL"
    if not cond:
        FAILURES.append(label)
    return status


def mpf(x):
    """Convert a SymPy number to an mpmath number at full precision."""
    return mp.mpf(sp.N(x, 80).__str__()) if not isinstance(x, mp.mpf) else x


# ---------------------------------------------------------------- profile
# a(z) = 1_[1,9/2)(z) + 1_[4/3,4)(z)
CUTS = [Q(1), Q(4, 3), Q(4), Q(9, 2)]


def order(z):
    return int(bool(1 <= z) and bool(z < Q(9, 2))) + int(bool(Q(4, 3) <= z) and bool(z < 4))


z = sp.symbols("z", positive=True)
R = sp.integrate(1 / z**2, (z, 1, Q(9, 2))) + sp.integrate(1 / z**2, (z, Q(4, 3), 4))
BSTAR = sp.simplify(sp.integrate(1 / z, (z, 1, Q(9, 2))) + sp.integrate(1 / z, (z, Q(4, 3), 4)))
print("== Profile")
print(f"  R = {R}  [{ok(R == Q(23, 18), 'R')}],  B_* = {sp.nsimplify(sp.expand_log(BSTAR))}"
      f"  [{ok(sp.simplify(BSTAR - sp.log(Q(27, 2))) == 0, 'B*')}]")

# ---------------------------------------------------------------- 1. fee Phi
print("\n== 1. Spectral fee Phi (Section 4)")
s, t = sp.symbols("s t", positive=True)
# reciprocal frequency s = 1/z: intervals [l,h] with order w
IV = [(Q(2, 9), Q(1, 4), 1), (Q(1, 4), Q(3, 4), 2), (Q(3, 4), Q(1), 1)]
gamma = mp.euler
GAM = gamma + mp.log(2 * mp.pi)


def Hfun(T):
    T = mp.mpf(T)
    return (T * mp.log(T) - (T - 1) * mp.log(T - 1)) / (T - 1)


# C_P = 1/2 sum a_I^2 R(I)(H(T_I) - Gamma_0) - 1/2 sum_{I<J} a_I a_J int int 1/|s-s'|
CP = mp.mpf(0)
for (l, h, w) in IV:
    CP += mp.mpf(w * w) / 2 * mpf(h - l) * (Hfun(mpf(h) / mpf(l)) - GAM)
for i, (l, h, w) in enumerate(IV):
    for (u, v, j) in IV[i + 1:]:
        cross = sp.integrate(sp.integrate(1 / (t - s), (t, u, v)), (s, l, h))
        CP -= mp.mpf(w * j) / 2 * mpf(cross)
# D_+ = 1/4 int int a(1/s)a(1/s')/(s+s') ds ds'  (reflection sign +1)
DP = mp.mpf(0)
for (l, h, w) in IV:
    for (u, v, j) in IV:
        DP += mp.mpf(w * j) / 4 * mpf(sp.integrate(sp.integrate(1 / (s + t), (t, u, v)), (s, l, h)))
# C^0 = sum_p log p sum_{i>=1} int a(z) a(z/p^i) dz/z^2, computed in z-frequency
C0 = mp.mpf(0)
coef = {}
for p in sp.primerange(2, 50):
    for i in range(1, 8):
        q = p**i
        pts = sorted(set(CUTS + [c * q for c in CUTS]))
        tot = Q(0)
        for a_, b_ in zip(pts, pts[1:]):
            mid = (a_ + b_) / 2
            tot += order(mid) * order(mid / q) * (1 / a_ - 1 / b_)
        if tot:
            coef[q] = tot
            C0 += mpf(tot) * mp.log(p)
print(f"  overlap coefficients by prime power: {coef}  "
      f"[{ok(coef == {2: Q(29, 36), 3: Q(2, 9), 4: Q(1, 36)}, 'overlaps')}]")
PHI = (CP + DP + C0) / (2 * mpf(R))
L = mp.log
PHI_CLOSED = (100 * L(2) + 626 * L(3) - 160 * L(5) - 88 * L(11) + 34 * L(17)
              - 38 * L(19) - 164 * GAM) / 368
print(f"  C_P = {mp.nstr(CP, 30)}")
print(f"  D_+ = {mp.nstr(DP, 30)}")
print(f"  C^0 = {mp.nstr(C0, 30)}")
print(f"  Phi (definitions)  = {mp.nstr(PHI, 50)}")
print(f"  Phi (closed form)  = {mp.nstr(PHI_CLOSED, 50)}  "
      f"[{ok(abs(PHI - PHI_CLOSED) < mp.mpf(10)**-50, 'Phi closed form')}]")
print(f"  Phi < -.33454 with margin {mp.nstr(mp.mpf('-0.33454') - PHI, 12)}  "
      f"[{ok(PHI < mp.mpf('-0.33454'), 'fee')}]")
print(f"  Gamma = {mp.nstr(GAM, 20)} > 2.41508  [{ok(GAM > mp.mpf('2.41508'), 'Gamma')}]")
print(f"  B_*/2 = {mp.nstr(mpf(BSTAR) / 2, 15)} < 1.302  [{ok(mpf(BSTAR) / 2 < mp.mpf('1.302'), 'B*/2')}]")
# ---------------------------------------------------------------- 2. calibration
print("\n== 2. Calibration rows of Section 6 (I_j = RI_j / R; margins in units of 1e-8)")
S = [L(2) / 2 - L(3) / 4, L(2) / 2 + L(3) / 4]
PSCALE = mp.mpf(10)**8
ROWS = [(1, 1, 0, 436, 31262342), (1, 1, 1, 331, 14878602), (3, 2, 0, 1233, 82082528),
        (3, 2, 1, 1000, 35414709), (5, 4, 0, 2135, 149420226), (5, 4, 1, 1622, 69156625),
        (6, 5, 0, 2578, 181849129), (6, 5, 1, 1959, 84921635), (7, 6, 0, 3020, 213938527),
        (7, 6, 1, 2294, 100428661), (8, 7, 0, 3460, 245818291), (8, 7, 1, 2628, 115776409),
        (Q(7, 2), Q(5, 2), 0, 1462, 99465213), (Q(9, 2), Q(7, 2), 1, 1453, 61121364),
        (2, 1, 0, 750, 44200000), (2, 1, 1, 750, 12001123),
        (Q(5, 2), 1, 0, 1000, 45500000), (Q(5, 2), 1, 1, 500, 19000000)]


def gainI(c0, d0, j, w):
    """I_j(c0,d0,w) of Lemma 5.1, by quadrature with every kink as a breakpoint."""
    c0, d0, w = mpf(c0), mpf(d0), mpf(w)

    def integrand(zz):
        x = w * zz
        o = (1 if 1 <= zz < 4.5 else 0) + (1 if mp.mpf(4) / 3 <= zz < 4 else 0)
        if o == 1:
            return min(x / 2, c0 - x / 2) / zz**2
        if o == 2:
            return min(x, d0, 2 * c0 - x) / zz**2
        return mp.mpf(0)

    pts = {mp.mpf(1), mp.mpf(4) / 3, mp.mpf(4), mp.mpf(9) / 2}
    for k in (c0 / w, 2 * c0 / w, d0 / w, (2 * c0 - d0) / w):
        if 1 < k < 4.5:
            pts.add(k)
    pts = sorted(pts)
    total = mp.mpf(0)
    for a_, b_ in zip(pts, pts[1:]):
        total += mp.quad(integrand, [a_, b_])
    return (total - w * S[j]) / mpf(R)


MARGINS = []
VAL = {}
tuned, extra = [], []
print(f"  {'c0':>4} {'d0':>4} {'j':>2} {'1000w':>6} {'P*I_j':>22} {'listed':>10} {'margin/1e-8':>16}")
for (c0, d0, j, wm, lb) in ROWS:
    v = gainI(c0, d0, j, Q(wm, 1000))
    VAL[(c0, d0, j)] = v
    marg = v * PSCALE - lb
    # Exact symbolic value, with no numerical quadrature input.
    wq = Q(wm,1000)
    sj = sp.log(2)/2 + (-1 if j == 0 else 1)*sp.log(3)/4
    if c0 == Q(5,2):
        exact = (sp.log(Q(4,3))/2+Q(1,2)+Q(5,72)-sp.log(Q(9,8))/2-sj if j == 0
                 else 3*sp.log(Q(3,2))/4+Q(1,4)-sj/2)
    else:
        xx = d0**2*(2*c0-d0)**2/(24*wq**4)
        exact = wq*(sp.log(xx)/2-sj)+2*wq-17*Q(c0)/36
    delta = exact/R-Q(lb,10**8)
    MARGINS.append(int(mp.floor(mpf(delta)*10**16)))
    ok(abs(mpf(delta)-marg/PSCALE)<mp.mpf('1e-50'),f"symbolic margin {c0},{d0},{j}")
    (extra if (c0,d0,j) in [(2,1,0),(Q(5,2),1,0),(Q(5,2),1,1)]
     else tuned).append(((c0, d0, j), marg))
    # closed form (6.1) where its hypothesis holds
    w = mpf(Q(wm, 1000))
    cf = ""
    if mp.mpf(4) / 3 <= mpf(d0) / w <= (2 * mpf(c0) - mpf(d0)) / w <= 4:
        X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
        closed = (w * (L(X0) / 2 - S[j]) + 2 * w - 17 * mpf(c0) / 36) / mpf(R)
        cf = "closed form " + ok(abs(closed - v) < mp.mpf(10)**-55, f"closed {c0},{d0},{j}")
        flo = int(mp.floor(PSCALE * L(X0)))
    print(f"  {str(c0):>4} {str(d0):>4} {j:>2} {wm:>6} {mp.nstr(v * PSCALE, 18):>22} {lb:>10} "
          f"{mp.nstr(marg, 10):>16}  [{ok(marg > 0, f'row {c0},{d0},{j}')}] {cf}")
ok(len(tuned)==15 and len(extra)==3,"margin split")
mt = [m for _, m in tuned]
print(f"  15 tuned rows: margins from {mp.nstr(min(mt), 14)} to {mp.nstr(max(mt), 14)} units of 1e-8")
for key, m in extra:
    print(f"  coarse row {key}: margin {mp.nstr(m / PSCALE, 14)} (= {mp.nstr(m, 8)} units of 1e-8)")
print(f"  [{ok(mp.mpf('0.29') <= min(mt) and max(mt) <= mp.mpf('9.70'), 'tuned margin range 0.29-9.70')}]"
      " tuned margins lie in [0.29, 9.70] units of 1e-8")
print(f"  [{ok(all(mp.mpf('4.3e-4') <= m / PSCALE <= mp.mpf('8.5e-4') for _, m in extra), 'coarse margin range')}]"
      " coarse margins lie in [4.3e-4, 8.5e-4]")
# R I_j values of the last two rows, as printed after the table
v1 = (L(mp.mpf(4) / 3) / 2 + mp.mpf(1) / 2 + mp.mpf(5) / 72 - L(mp.mpf(9) / 8) / 2 - S[0])
v2 = (3 * L(mp.mpf(3) / 2) / 4 + mp.mpf(1) / 4 - S[1] / 2)
print(f"  printed R*I_j for (5/2,1,0),(5/2,1,1): "
      f"[{ok(abs(v1 / mpf(R) - VAL[(Q(5, 2), 1, 0)]) < mp.mpf("1e-55") and abs(v2 / mpf(R) - VAL[(Q(5, 2), 1, 1)]) < mp.mpf("1e-55"), 'last two closed')}]")
# floors of P log X0 printed in the table
FLOORS = [14239831, 124449378, 14302835, 98082925, 14418724, 124341400, 14458667, 124290573,
          14332086, 124316011, 14314126, 124332321, 14346098, 124244675, 16989903, 16989903]
fl_ok = True
for (c0, d0, j, wm, lb), fl in zip(ROWS, FLOORS):
    w = mpf(Q(wm, 1000))
    X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
    fl_ok &= int(mp.floor(PSCALE * L(X0))) == fl
print(f"  column floor(P log X_0) for 16 rows  [{ok(fl_ok, 'floor column')}]")

# ---------------------------------------------------------------- 3. Lemma 6.1
print("\n== 3. Calibration consequences (Lemma 6.1)")
T = Q(11535, 100000)
DK = {5: Q(3030790, 10**8), 6: Q(2517312, 10**8), 7: Q(2153207, 10**8), 8: Q(1881325, 10**8)}
d = lambda k: DK[min(k, 8)]
G = lambda k: T - d(k) / k
LB = {(c0, d0, j): Q(lb, 10**8) for (c0, d0, j, wm, lb) in ROWS}
first = LB[(1, 1, 0)] + LB[(1, 1, 1)]
print(f"  first two lower bounds {float(first)} > 4T = {float(4 * T)}  [{ok(first > 4 * T, 'increment')}]")
for k in range(5, 9):
    pair = LB[(k, k - 1, 0)] + LB[(k, k - 1, 1)]
    print(f"  k={k}: {float(pair):.8f} >= 4(kT-d_k) = {float(4 * (k * T - d(k))):.8f}  "
          f"[{ok(pair >= 4 * (k * T - d(k)), f'pair {k}')}]")
print(f"  2(T+d_5-d_6) = {float(2 * (T + d(5) - d(6))):.8f} < .241  "
      f"[{ok(2 * (T + d(5) - d(6)) < Q(241, 1000), 'dyadic Y rate')}]")

# ---------------------------------------------------------------- 4. budgets
print("\n== 4. Local budgets (Propositions 5.3, 7.1-7.3), exact rationals")
RR = Q(23, 18)
D0 = lambda l: (Q(l) / 2 - Q(3, 8)) / RR
D1 = lambda l: (Q(l) / 2 - Q(29, 72)) / RR
# Proposition 5.3 word sums
for Lv in [Q(1), Q(3, 2), Q(2), Q(19, 8), Q(15, 8), Q(5, 2)]:
    close = Q(1, 9) * ((1 - Lv) / 2 + Q(1, 4)) + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    anyc = Q(1, 9) * (1 - Lv) / 2 + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    ok(close == -(Lv / 2 - Q(29, 72)) and anyc == -(Lv / 2 - Q(3, 8)), f"dyadic words {Lv}")
for Lv, c in [(Q(1), Q(7, 23)), (Q(1, 2), Q(5, 46))]:
    tot = Q(1, 12) * min(Q(1, 2), 1 - Lv) + Q(1, 36) * min(Q(0), 1 - 3 * Lv) - Lv / 3
    ok(-tot / RR == c, f"ternary words {Lv}")
ok(Q(1, 2) / (2 * RR) == Q(9, 46), "1/(4R)")
print(f"  Prop 5.3 cost table: D_1, D_0, 7/23, 5/46, 1/(4R)=9/46  "
      f"[{'FAIL' if any(f.startswith(('dyadic words', 'ternary words', '1/(4R)')) for f in FAILURES) else 'OK'}]")
a = lambda key: LB[key]
J = (a((Q(7, 2), Q(5, 2), 0)) + a((Q(9, 2), Q(7, 2), 1))) / 4
BUD = [
    ("7.1 X, e=2", 2 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 4 + 1 / (24 * RR), Q(9, 46), "<"),
    ("7.1 Y, e=2", 6 * T - (a((3, 2, 0)) + a((3, 2, 1))) / 2, Q(9, 46), "<"),
    ("7.2 X, e=2", 5 * T / 2 + Q(7, 46) - Q(1, 8) - a((2, 1, 1)) / 4, Q(7, 23), "<"),
    ("7.2 Y, e=2", 5 * T - Q(1, 4) - a((2, 1, 1)) / 2, Q(7, 23), "<"),
    ("7.2 X, e=1", 5 * T + Q(5, 92) - Q(1, 8) - J, Q(5, 46), "<"),
    ("7.2 Y, e=1", 10 * T - Q(1, 4) - 2 * J, Q(5, 46), "<"),
    ("7.3 X unit, odd D: D_1(1)", D1(1), Q(7, 92), "<="),
    ("7.3 X unit, d=24,40: D_1(19/8)", D1(Q(19, 8)), Q(113, 184), "<="),
    ("7.3 X nu(A)=5/2, d=24,40", 5 * T / 2 + D0(Q(2)) - Q(1, 6), Q(113, 184), "<"),
    ("7.3 X m>=3 unramified", 5 * T - Q(1, 4) - (a((3, 2, 0)) + a((3, 2, 1))) / 4, Q(7, 92), "<"),
    ("7.3 X m>=3, d=24,40", 3 * T - Q(1, 4) + D0(Q(2)) / 2 + 1 / (4 * RR), Q(113, 184), "<"),
    ("7.3 Y unit, odd D: D_0(1)", D0(1), Q(241, 1000), "<="),
    ("7.3 Y unit, d=24,40: D_0(5/2)", D0(Q(5,2)), 6*T, "<"),
    ("7.3 Y d=24,40, zero weight start", 6*T - 2*Q(0), Q(6921,10000), "<="),
]
for k in range(6, 13):
    BUD.append((f"7.3 Y unramified k={k}", 2 * (T + d(k - 1) - d(k)), Q(241, 1000), "<"))
for name, lhs, rhs, rel in BUD:
    good = lhs < rhs if rel == "<" else lhs <= rhs
    print(f"  {name:<30} {float(lhs):.10f} {rel} {float(rhs):.10f}  margin {float(rhs - lhs):.3e}  "
          f"[{ok(good, name)}]")

print("== Extra local comparisons")
ok(D1(Q(15,8))==Q(77,184) and 5*T/2+D0(Q(3,2))-Q(1,6)<Q(77,184)
   and 3*T-Q(1,4)+D0(Q(3,2))/2+1/(8*RR)<Q(77,184),'X dyadic different two')
pair2 = (LB[2,1,0]+LB[2,1,1])/2
pair3 = (LB[3,2,0]+LB[3,2,1])/2
ok(D0(2)==Q(45,92) and max(6*T-pair2,7*T-(LB[Q(5,2),1,0]+LB[Q(5,2),1,1])/2)<D0(2),
   'Y dyadic different two')
ok(4*T-pair2<Q(9,46) and 8*T-pair3<Q(336,1000)<5*T,'small term contacts')
ok(D0(Q(7,6))==Q(15,92) and D0(Q(25,12))==Q(48,92)<5*T
   and D0(Q(31,12))==Q(66,92)<5*T+Q(9,46),'small term two')
for idx in (1,2):
    depth = Q(5,idx)
    ok(1-depth/6-(1-Q(1,idx))==depth/30,'exact order five at odd primes')
    ok(Q(3,2)-depth/6-Q(idx,2)==depth/30,'exact order five at three')
ok(1/(60*RR)==Q(3,230),'exact order five coefficient')
for size,mul,threshold in [(12,5,30),(6,1,13)]:
    ok((threshold-mul*L(2))/size-L(3)/4-mp.mpf('.33454')>mp.mpf('1.302'),
       'overweight case')

print("== Directed endpoints")
root = Path(__file__).resolve().parents[1]
paper = (root/'paper'/'main.tex').read_text()
report = (root/'verify'/'results.txt').read_text()
jdata = (root/'verify'/'endpoints.txt').read_text().strip()
decoder = json.JSONDecoder()
arrays = []
while jdata:
    obj,end = decoder.raw_decode(jdata)
    arrays.append(obj)
    jdata = jdata[end:].strip()
constants, logs, rows, cal, roots = arrays
P = 10**8
def floorlog(r,t=P):
    return int(mp.floor(t*L(mpf(r))))
def up(r):
    return Q(floorlog(r)+1,P)
args = [2,3,5,7,11,13,17,19,Q(27,2),Q(49682369541,10**10),Q(513,512),100,
        Q(62831852,10**7),Q(4,3),Q(9,8),Q(3,2)]
ok([Q(u,v) for u,v,_,_ in logs]==args,'arguments')
for u,v,lo,hi in logs+cal:
    val = L(mpf(Q(u,v)))
    ok(lo==floorlog(Q(u,v)) and hi==lo+1 and lo<P*val<hi, f'log{u}/{v}')
    print(f'  log({u}/{v}) = {mp.nstr(val,53)}  [{lo},{hi}]/10^8')
ok([entry[2] for entry in cal]==FLOORS,'calibration logs')
for (u,v,_,_), (c0,d0,j,w,_) in zip(cal,ROWS[:16],strict=True):
    ok(Q(u,v)==Q(d0)**2*(2*c0-d0)**2/(24*Q(w,1000)**4),'calibration argument')
ok(str(MARGINS) in report,'margin transcript')
for (c0,d0,j,w,lb),m in zip(ROWS,MARGINS,strict=True):
    ok(f'&{j}&{w}&' in paper and f'&{lb}&{m}' in paper,'printed calibration')
f12 = floorlog(args[9],P//4)+1
f6 = floorlog(2,P//2)+1
fs = floorlog(Q(513,512),P//2)+1
saving = int(mp.floor(-PHI*10**5))*1000
ok(constants==[int(1000*(8*T-pair3))+1,f12,f6,fs,floorlog(Q(27,2),500)*100000+100000,
               saving,int(2000*(T+d(5)-d(6)))+1],'derived constants')
s0 = int(mp.floor(mp.sqrt(3)*10**6))
args0 = [2*10**6+s0+1,2*10**6-s0]
cubes = [int(mp.floor(mp.root(mpf(u)/10**6,3)*10**5))+1 for u in args0]
zroots = [mp.findroot(lambda x:x**3-3*mpf(u)/10**5*x-4,2) for u in cubes]
ok(roots==[s0,s0+1]+args0+cubes+[int(mp.floor(z*10**5))+1 for z in zroots],
   'adjacent integer certificates for nested radicals')
for z in zroots:
    print('  directed cubic input root',mp.nstr(z,53))
for sign, z in [(1,'2.50061'),(-1,'1.98681')]:
    rr = mp.root(2+sign*mp.sqrt(3),3)
    val = mp.findroot(lambda x:x**3-3*rr*x-4,mp.mpf(z))
    ok(val<mp.mpf(z),'cubic bound')
    print('  cubic',mp.nstr(val,53))
ok(3*mp.mpf('1.55114')*mp.mpf('2.50061')+4<mp.mpf('2.50061')**3 and
   3*mp.mpf('.64470')*mp.mpf('1.98681')+4<mp.mpf('1.98681')**3,'rounded cubics')
all_d = [15,20,24,40,52,35]
ok([x[0] for x in rows]==all_d,'fields')
for disc,window,last,rec,tn,td,*cells in rows:
    main = disc!=35
    ok(window==(42 if main else 37),'window')
    y = Q(241,1000) if disc%2 else D0(2) if disc%8 else 6*T
    x = D1(1) if disc%2 else D1(Q(15,8)) if disc%8 else D1(Q(19,8))
    tri = Q(7,23) if disc%3==0 else Q(5,46)
    fixed = (tri+Q(1,4))*up(3)+sum(up(p)/(4*RR) for p in sp.factorint(disc) if p>=5)-Q(saving,P)
    def cap(k):
        t = 1 if k==5 else 2
        return (fixed+Q(f12 if t==1 else f6,P)+up(2)*(x if t==1 else y))/(t*(G(k)-Q(1,12)))
    thin2 = 5*T+Q(9,46)*int(disc%8==0) if main else Q(336,1000)
    thin = (fixed+Q(fs,P)+up(2)*thin2)/(2*(G(5)-Q(1,12))-Q(4 if main else 3,230))
    ok(thin==Q(tn,td) and mpf(thin)<window*L(2) and
       (2*window if main else 3*window)>=81, f'thin {disc}')
    ok((fixed+Q(f6,P)+up(2)*y)/(2*(T-Q(1,12)))>13 and cap(5)>30,'small heights')
    gap = Q(floorlog(2 if main else 3),P)
    n = max(k for k in range(5,129) if gap*k<=2*cap(k))
    C = 1+int(max((k-1)*cap(k) for k in range(5,n+1)))
    ok((last,rec)==(n,C) and f'D=-{disc} N={n} C={C} thin={thin}' in report,'gap')
    line = str(disc)
    for k in range(5,9):
        h,b,num,den = cells[4*(k-5):4*(k-4)]
        val = cap(k)
        label = f'{disc}, order {k}'
        ok(val==Q(num,10**5*den) and h==int(val*10**5)+1 and
           b==int(mp.floor(mpf(val)/L(2)))+1 and cap(k+1)<val,'grid '+label)
        ok((b-1)*up(2)<=val<Q(h,100000)<b*(up(2)-Q(1,P)) and
           (b<=window)==(k>=6),'coverage '+label)
        grid = f'{h//100000}.{h%100000:05d}'
        line+=f'&{grid}&{b}'
        ok(f'k={k} comparison={val} H<{grid} M<2^{b}' in report,'fraction '+label)
        print(f'  d={label} H < {mp.nstr(mpf(val),54)} < {grid}  b={b}')
    ok(line+f'&{last}&{rec}' in paper, 'paper row '+str(disc))
    print('  small-term cap',mp.nstr(mpf(thin),54))

print('== Class groups and ideal counts')
from math import isqrt, gcd
from sympy.matrices.normalforms import hermite_normal_form
h2 = []
for m in range(1,53):
    if any(v!=1 for v in sp.factorint(m).values()):
        continue
    D = m if m%4==3 else 4*m
    if D>52:
        continue
    forms = [(a,b,c) for a in range(1,6) for b in range(-a,a+1)
             for c in range(a,16) if 4*a*c-b*b==D and gcd(a,b,c)==1 and
             (b>=0 or abs(b)<a<c)]
    if len(forms)==2:
        h2.append(D)
ok(sorted(h2)==[15,20,24,35,40,51,52],'fundamental ordering')
for disc in all_d:
    t = disc%2
    c = (disc+t)//4
    q,r = (3,0) if disc==35 else (2,c%2)
    ok(2*mp.sqrt(disc)/mp.pi<mp.mpf('4.6'),'Minkowski')
    A = sp.Matrix([[q,-r],[0,1]])
    def ideal_mul(u,v):
        return sp.Matrix([[u[0],-c*u[1]],[u[1],u[0]+t*u[1]]])*v
    for p in [2,3]:
        for a in range(p):
            if (a*a-t*a+c)%p:
                continue
            B = sp.Matrix([[p,-a],[0,1]])
            basis = hermite_normal_form(ideal_mul(A[:,0],B).row_join(ideal_mul(A[:,1],B)))
            gens = [(x,y) for x in range(-4,5) for y in range(3)
                    if x*x+t*x*y+c*y*y==q*p and (y>0 or x>0)
                    and hermite_normal_form(ideal_mul([x,y],sp.eye(2)))==basis]
            ok(len(gens)==1 and str((p,a,gens[0])) in report,'paired lattice')
    w = 37 if disc==35 else 42
    bound = 4**w
    R0 = int(sp.integer_nthroot(bound,5)[0])
    # Determine the class of each prime by the norm form, no genus oracle.
    represented = {a*a+t*a*b+c*b*b for b in range(isqrt(4*R0//disc)+1)
                   for a in range(-2*isqrt(R0)-2,2*isqrt(R0)+3)}
    ok(q not in represented,'nonprincipal')
    prime_list = []
    for p in sp.primerange(2,R0+1):
        split = sp.kronecker_symbol(-disc,p)
        if split==-1:
            if p*p<=R0:
                prime_list.append((p*p,False))
        else:
            prime_list.extend([(p,p not in represented)]*int(1+split))
    prime_list.sort()
    size = len(prime_list)
    def census(i,limit,odd):
        # Recursive totals over prime ideals, with norm sum relative to this node.
        n = 1
        a = b = int(not odd)
        while i<size:
            p,bit = prime_list[i]
            v = p**5
            if v>limit:
                break
            flip = odd
            i += 1
            while v<=limit:
                flip ^= bit
                j,k,l = census(i,limit//v,flip)
                n += j
                a += k
                b += v*l
                v *= p
        return n,a,b
    n,a,b = census(0,bound,False)
    match = re.search(rf'^join {disc} 5 {w} (.+)$',report,re.M)
    row = list(map(int,match[1].split()))
    ok(row[:4]==[size,n,a,b%(2**64)] and row[-1]==0,'independent census')
    ok('&'.join(map(str,[disc,w,size,n,a]+row[-3:])) in paper,'paper counts')
    print('  d',disc,'primes',size,'ideals',n,'principal',a)
if FAILURES:
    raise ArithmeticError(FAILURES)
print('ALL INDEPENDENT CHECKS PASSED')
