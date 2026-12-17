# A Mean-Curvature Gap for Static Vacuum Einstein Extensions of Non-Round Two-Spheres

**PC-2449 · Gravitation & Geometric Analysis**

We answer **PC-2449** in the affirmative — proving a strictly stronger $L^2$ mean-curvature gap that removes **both** the Morse nondegeneracy assumption on critical points of $K_\gamma$ in $\{K_\gamma > 0\}$ (Anderson, *Beijing J. Pure Appl. Math.* **1**, 405–454, 2024; `arXiv:2308.01202`, Theorem 3.5) **and** any derivative bound $\|H\|_{C^{3,\alpha}} \le B$:

- **Main Theorem ([PROOF.md](PROOF.md)):** For every smooth non-round Riemannian metric $\gamma$ on $S^2$, there exists a constant $h_\gamma > 0$ depending only on $\gamma$ such that every smooth one-ended asymptotically flat static vacuum exterior $(M, g, u)$ diffeomorphic to $\mathbb R^3 \setminus B$ with positive lapse $u \to 1$ at infinity, induced boundary metric $\gamma$, and outward-normal mean curvature $H > 0$ satisfies
  $$\left(\frac{1}{16\pi}\int_{S^2} H^2\,dA_\gamma\right)^{1/2} \ge h_\gamma.$$
  In particular, setting $h_0(\gamma, B) = h_\gamma\sqrt{16\pi / |S^2|_\gamma} > 0$, no static vacuum extension exists whenever $0 < H < h_0(\gamma, B)$ pointwise on $S^2$.
- **Method:** Green's identity gives $m < C$ for the ADM mass $m$ and boundary harmonic capacity $C = (4\pi)^{-1}\int_{S^2}\mu\,dA_\gamma$. Applying Miao's mass–capacity inequality after a harmonic conformal change $\bar g = V^4 g$ forces $a = 2\mu$ to lie within $O(\|H\|_2)$ in $L^2$ of a two-valued $\{0, 1/(2C)\}$ profile (Lemma 1). Separately, applying an Atiyah–Patodi–Singer boundary Dirac index argument to the negative-mass scalar-flat conformal exterior $k = ((1 + G)/2)^4 g$ forces $\lambda_1^+(D_{w^2\gamma}) < 1$ for $w = a + H/2$ (Lemma 2), and Wang–Zhang's sharp two-dimensional spinorial Sobolev stability inequality (`Adv. Math.` **505**, 111318, 2026) forces $w$ close in $L^2$ to a scaled Möbius round conformal factor $s\rho$ (Lemma 3). Compactifying the Möbius parameter ball $|p| \le 1$ yields a uniform positive $L^2$ variance gap separating all scaled round conformal factors from all two-valued profiles on any fixed non-round $(S^2, \gamma)$, even on spheres containing locally round caps or under degenerating Möbius transformations $|p| \to 1$ (Lemma 4).
- **Verification Scope:** [`PC2449.lean`](PC2449.lean) formally verifies the compactified Möbius gap, Bochner integral comparisons, rescaling/stability transfers, and final threshold contradiction in Lean 4.35.0 (`[propext, Classical.choice, Quot.sound]` only), and [`verify_pc2449.py`](verify_pc2449.py) verifies 23 exact SymPy identities, 3 rational bounds, and Lean compilation. Smooth exterior elliptic/Fredholm theory and cited mass–capacity and spinorial Sobolev theorems are established in [`PROOF.md`](PROOF.md).

## Offline Verification

```sh
python3 -I -B verify_pc2449.py
sh check_lean.sh
shasum -a 256 -c SHA256SUMS.txt
```

If Mathlib `.olean` dependencies are not pre-populated in `.lake`, run `lake exe cache get` or set `MATHLIB_CACHE` to a precompiled Mathlib `v4.35.0` `.lake` directory.
