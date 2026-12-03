"""A-71: module-level branch images (method of review/F-62/f62_branch.py, copied).
Checks whether 'span of branch images = n' forces the pencil to be regular.
Prediction (recorded in log A741 before running): phi = diag(s, t^2) has span 2 with a singular
pencil (H_s = diag(1,0), H_t = 0), so 'span = n => regular' is false; Sch^Sel (H_s nondegenerate) fails there.
Also an even pencil (symmetric + alternating) with distinct roots: span 2 and det H_s != 0.
"""
import sympy as sp
s, t, u, a, b = sp.symbols('s t u a b')

def branch_line(phi, param):
    M = sp.simplify(phi.subs({s: param[0], t: param[1]}))
    lines = []
    for v in M.nullspace():
        v = sp.Matrix([sp.together(x) for x in v])
        den = sp.lcm([sp.fraction(x)[1] for x in v]); v = sp.expand(v * den)
        while all(sp.expand(x).subs(u, 0) == 0 for x in v):
            v = sp.Matrix([sp.cancel(x / u) for x in v])
        lines.append(list(v.subs(u, 0)))
    return lines

def report(name, phi, branches):
    Hs = phi.applyfunc(lambda e: sp.diff(e, s).subs({s: 0, t: 0}))
    Ht = phi.applyfunc(lambda e: sp.diff(e, t).subs({s: 0, t: 0}))
    print(f"== {name}: phi = {phi.tolist()}, det phi = {sp.factor(phi.det())}")
    print(f"   H_s = {Hs.tolist()}, H_t = {Ht.tolist()}, det(a H_s + b H_t) = {sp.factor((a*Hs + b*Ht).det())}, det H_s = {Hs.det()}")
    allv = []
    for bn, par in branches:
        L = branch_line(phi, par); allv += L
        print(f"   branch {bn}: g_f = {len(L)}, image at P = {L}")
    print(f"   span = {sp.Matrix(allv).rank() if allv else 0} (n = {phi.shape[0]})")

report("singular pencil, span n", sp.Matrix([[s, 0], [0, t**2]]), [("s=0", (0, u)), ("t=0", (u, 0))])
# even pencil: s*H + t*A, H = diag(1,-1) symmetric, A = [[0,1],[-1,0]] alternating; det = t^2 - s^2
report("even pencil, distinct roots", sp.Matrix([[s, t], [-t, -s]]), [("t=s", (u, u)), ("t=-s", (u, -u))])
# even pencil with det H = 0: H = diag(1,0), A alternating -> det = t^2 : cyc root [1:0] double
report("even pencil, det H_s = 0", sp.Matrix([[s, t], [-t, 0]]), [("t=0 (double)", (u, 0))])
