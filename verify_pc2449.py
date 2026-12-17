#!/usr/bin/env python3
"""Offline verification for PC-2449. Offline symbolic and Lean 4.35.0 verification for PC-2449.

This checks exact formulae and the Lean reduction. It does not implement the
geometric PDEs or prove the external comparison and stability theorems.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import sympy as S

ROOT = Path(__file__).resolve().parent
Q = S.Rational
checks = 0


def require(value, message):
    if not value:
        raise RuntimeError(message)


def zero(expression, label):
    global checks
    result = S.cancel(expression)
    require(result == 0, f"{label} failed with {result}")
    checks += 1


def mass_and_spin():
    C, m, v, c, I, mu, H, f, w, r = S.symbols("C m v c I mu H f w r", positive=True)
    a = c*v**3
    zero(a*v - (c*v**2)**2/c, "capacity integrand")
    zero(a**2/v**2 - (c*v**2)**2, "transformed flux norm")
    Cp = C*I
    mp = m - 2*(C-Cp)
    zero(2*Cp-mp-(2*C-m), "mass numerator")
    zero(Cp**2*I-C**2*I**3, "moment power")
    zero(a**2+2*c*a-3*(c*v**2)**2-c**2*v**3*(v-1)**2*(v+2),
         "moment identity")
    y = S.symbols("y")
    upper = 36*v**3*(v+2)-(v**2+v+1)**2
    require(all(i > 0 for i in S.Poly(upper.subs(v,y+Q(1,2)),y).all_coeffs()),
            "moment bound for v >= 1/2")
    # 36(1-v)^2(v+2) >= 18 and v^3 <= 1/8 on the lower interval.
    require(36*Q(1,2)**2*2 > Q(1,2)**3, "small-v coefficient")
    V = Q(1,2)
    q = V**(-2)*(H+4*(mu/2)/V)/2
    zero(q - 4*(H/2+2*mu), "conformal boundary curvature")
    zero(q**2*V**4-(H/2+2*mu)**2, "weighted boundary metric")
    zero(r**(-Q(3,2))*r**(-Q(1,2))*r**2-1, "Dirac pairing weight")
    zero((r**(-Q(3,2)))**Q(4,3)*r**2-1, "critical Dirac norm weight")
    zero(w**2+2*f**3/w-3*f**2-(w-f)**2-2*f*(w-f)**2/w, "spin deficit")
    u = S.symbols("u", positive=True)
    # On a Schwarzschild coordinate sphere of areal radius r.
    M = r*(1-u**2)/2
    Hs = 2*u/r
    zero(Hs*M/r**2-(1/r**2-Hs**2/4)*u, "static boundary sign")
    Cs = r*(1+u)/2
    zero(Cs-M-Cs*u, "capacity flux identity")
    zero(2*Cs/r-(1+u), "sharp L^2 flux bound")
    zero((2*Cs/r**2+Hs/2)*r-(1+2*u), "sharp weighted bound")


def mobius():
    d, j, k, n, c, s, ell, M = S.symbols("d j k n c s ell M", positive=True)
    # Basis x, p, X where x is a point and X any tangent vector.
    # j=p.x, k=p.X, n=|X|^2. Rational identities are independent of signs.
    gram = S.Matrix([[1,j,0],[j,1-d**2,k],[0,k,n]])
    x, p, X = [S.eye(3).col(i) for i in range(3)]
    def dot(a,b):
        return (a.T*gram*b)[0]
    Y = (d*x+(1+j/(1+d))*p)/(1+j)
    jp = S.cancel(dot(p,Y))
    zero(dot(Y,Y)-1, "unit image")
    zero(1-jp-d**2/(1+j), "inverse conformal factor")
    back = (d*Y-(1-jp/(1+d))*p)/(1-jp)
    for i, row in enumerate(back-x):
        zero(row, f"inverse coordinate {i}")
    deriv = (d*X+k*p/(1+d)-k*Y)/(1+j)
    zero(dot(Y,deriv), "tangent image")
    zero(dot(deriv,deriv)-d**2*n/(1+j)**2, "conformal differential")
    b = s*d/((1+j)*ell)
    z = (1-jp)/(M*ell)
    zero(c*z - c*d/(s*M)*b, "round profile transfer")
    zero(b**2*ell**2 - s**2*d**2/(1+j)**2, "area transport")
    require(4*(Q(1,32)+Q(38,1216)) == Q(1,4), "threshold coefficients")


def lean():
    if os.environ.get("SKIP_LEAN") == "1":
        print("SKIP_LEAN=1: skipping Lean 4.35.0 check.", flush=True)
        return
    src = (ROOT / "PC2449.lean").read_text(encoding="utf-8")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src),
            "prohibited proof shortcut")
    proc = subprocess.run(["sh", str(ROOT / "check_lean.sh")], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, check=False)
    print(proc.stdout.strip(), flush=True)
    require(proc.returncode == 0, "Lean rejected PC2449.lean")
    require("Lean (version 4.35.0," in proc.stdout, "wrong Lean version")
    needed = set("fixed_boundary_gap miao_rescale stability_transfer extend_factor "
                 "small_norm negative_mass_spectral_test compact_gap boundary_obstruction".split())
    audits = re.findall(r"'PC2449\.(\w+)' depends on axioms:\s*\[([^]]*)\]", proc.stdout)
    require({t for t, _ in audits} == needed, "incomplete Lean axiom audit")
    for t, names in audits:
        require({n.strip() for n in names.split(",")} <=
                {"propext", "Classical.choice", "Quot.sound"}, f"unexpected axiom in {t}")


if __name__ == "__main__":
    mass_and_spin()
    mobius()
    print(f"{checks} exact symbolic identities and 3 rational bound checks passed.", flush=True)
    lean()
    print("ALL VERIFICATION CHECKS PASSED")
