# A mean curvature gap for static vacuum extensions of a fixed two-sphere

## Statement

Use the normal pointing from the boundary into the asymptotically flat end. Mean curvature is the sum of the two principal curvatures, positive on a Euclidean coordinate sphere in an exterior. Write $\sigma$ for the unit round metric. A round metric is a pullback of a positive constant multiple of $\sigma$.

**Theorem.** Let $\gamma$ be a smooth non-round metric on $S^2$. There is a number $h_\gamma>0$ such that every smooth asymptotically flat static vacuum exterior of the topology in PC-2449 with induced metric $\gamma$, positive normalized lapse up to the boundary and $H>0$ satisfies
\[
                \left(\frac1{16\pi}\int_{S^2} H^2\,dA_\gamma\right)^{1/2}
                  \ \ge h_\gamma .
\]
Consequently one can take $h_0(\gamma,B)=h_\gamma\sqrt{16\pi/|S^2|_\gamma}$ in the question. In particular neither a Morse condition nor a bound on derivatives of $H$ is required.

Here and below asymptotic flatness is in the usual smooth static sense of the problem. We use the one-ended asymptotically flat comparison theorems with metric decay $g_{ij}-\delta_{ij}=O_2(r^{-\tau})$, $\tau>1/2$, and integrable scalar curvature. The standard static asymptotics give decay of order one and $u=1-m/r+o(r^{-1})$, where $m$ is ADM mass [A0, (0.5), M, Proposition 8.1 and its proof]. All the exteriors are complete up to their compact boundary. We write $\Delta=\operatorname{div}\nabla$ and use Clifford multiplication squaring to minus the length squared.

The proof uses the capacitary potential, which has constant boundary value even when the static lapse does not. Two comparisons constrain its normal derivative. A mass inequality makes it close in $L^2$ to a function taking only two values. A negative mass Dirac test and stability of the sharp spinorial Sobolev inequality make it close to a scaled conformal factor of a round metric. We prove a uniform separation of these families, including degenerating conformal transformations.

## 1. Mass and an integral on the original sphere

Let $E h=(4\pi)^{-1}\int_{S^2}h\,dA_\gamma$ and $\|h\|_2=(E|h|^2)^{1/2}$. Thus $E1$ need not be one. On a smooth scalar-flat asymptotically flat exterior as above let $G$ be harmonic with $G=0$ on the boundary and $G\to1$ at infinity. Put
\[
 \mu=N G,\qquad C=E\mu,\qquad a=2\mu,\qquad A=Ea=2C,\qquad
 w=a+H/2,\qquad x=\|H/2\|_2.
\]
The exterior Dirichlet problem, maximum principle, Hopf lemma and flux formula give $0<G<1$ in the interior, $\mu>0$ and $G=1-C/r+o(r^{-1})$. We use the standard asymptotically flat harmonic expansion with differentiated remainder as in [M, §2 and §7]. For a static vacuum extension $R_g=0$ follows by tracing $u\operatorname{Ric}=\nabla^2u$. Green's formula for $u$ and $G$ gives
\[
                   C-m=E(u\mu)>0.                                    \tag{1}
\]
Indeed the flux of $u\nabla G-G\nabla u$ at infinity is $4\pi(C-m)$ and its flux on the inner boundary with exterior normal $-N$ is $-4\pi E(u\mu)$. This is the only use of the static system beyond scalar flatness and the mass coefficient. The argument applies more generally to scalar-flat exteriors with $m<C$.

We use the following two established inequalities of P. Miao [M, Corollary 7.1 and Theorem 7.3, also M2, Theorem 1.4]. On a complete orientable asymptotically flat three-manifold with one end, nonnegative scalar curvature, connected boundary and $H_2(M,\partial M;\mathbb Z)=0$ they give
\[
                    \|a\|_2\le 1+x,\qquad
              1-\frac{m}{2C}\le \|\mu\|_2 .                          \tag{2}
\]
Our manifold retracts onto its boundary, so the relative homology vanishes. Neither estimate assumes outer minimization.

**Lemma 1.** Suppose $m<C$, $H>0$. Set $c=1/A$, $v=(a/c)^{1/3}$ and $I=E[(c v^2)^2]$. Then
\[
 I\ge1,\qquad
 E\min\{a^2,(a-c)^2\}\le36\epsilon,\qquad
 \epsilon=(1+2x)^2-1 .
                                                                    \tag{3}
\]
Also $Ew^2\le1+\epsilon$ and $E(w-a)^2\le\epsilon$.

**Proof.** Let $V$ be harmonic on $M$ with $V=v$ on $S^2$ and $V\to1$ at infinity. It is smooth and bounded above and away from zero for each exterior. Write $V=1-d/r+o(r^{-1})$. For $\bar g=V^4g$,
\[
 \bar G=G/V,\quad
 \bar C=C-d=E(\mu v),\quad
 \bar m=m-2d,\quad
 \|\bar\mu\|_{2,\bar\gamma}^2=E(\mu^2/v^2).
\]
The first assertion follows from $\Delta_{V^4g}(G/V)=V^{-5}\Delta_gG$ for harmonic $V$. The second follows by expansion and Green's formula for $V,G$. The third follows by substituting $V^4=1-4d/r+o(r^{-1})$ in the ADM flux. The fourth uses $\bar N=V^{-2}N$, $G=0$ on the boundary, and $dA_{\bar\gamma}=v^4dA_\gamma$. The scalar curvature transformation $\bar R=V^{-5}(-8\Delta V+RV)$ gives $\bar R=0$, and all other hypotheses of (2) persist. In particular the second inequality can be used regardless of the sign of $\bar H$.

Since $a=cv^3$ and $cA=1$, we have $\bar C=E(a v)/2=CI$ and $\|\bar\mu\|_{2,\bar\gamma}^2=I/4$. Thus
\[
        0<C<2C-m=2\bar C-\bar m\le \bar C\sqrt I=C I^{3/2}.
\]
This moment comparison is also the regular zero area singularity mass inequality for $G^4g$ [R, Definition 2.9 and Theorem 4.6]. We gave the derivation to specify its hypotheses and constants.

Pointwise,
\[
             a^2+2ca-3(c v^2)^2=c^2 v^3(v-1)^2(v+2).
\]
For $v\le1/2$, $v^3\le36(v-1)^2(v+2)$ bounds $a^2$ by 36 times the displayed expression. For $v\ge1/2$,
$(v^2+v+1)^2\le36v^3(v+2)$. Indeed after subtracting the left side and writing $v=1/2+y$ the polynomial has strictly positive coefficients. This bounds $(a-c)^2$ by the same quantity. Integration gives (3) since $Ea^2+2-3I\le\epsilon$. The remaining estimates follow from (2), $\|w\|_2\le1+2x$, and $E(w-a)^2=x^2$. $\square$

## 2. A weighted boundary test for negative mass

We give the functional analytic details because replacing a constant spectral threshold by a function requires a change of boundary subspace.

**Lemma 2.** Let $(M,k)$ be a smooth one-ended asymptotically flat spin three-manifold as above, scalar flat with spherical compact boundary $(S,\beta)$. Suppose the ADM mass $m_k$ is strictly negative and $q=H_k/2>0$. Then the first positive eigenvalue of the intrinsic Dirac operator of $q^2\beta$ is strictly less than one.

**Proof.** The sphere has a unique spin structure. Use the boundary Dirac sign $\mathcal D_\beta$ of Bartnik–Chruściel [BC, (2.7)–(2.10)], so that the inner boundary expression is
\[
 B(\psi)=\int_S \big(\operatorname{Re}\langle\mathcal D_\beta\psi,\psi\rangle
                                     +q|\psi|^2\big)\,dA_\beta .
\]
The normal in their Clifford formula is the outward normal of the manifold, hence $-N$. Their scalar $H$ in (2.8) is $H_k$ with our convention. The two intrinsic Dirac sign choices have identical symmetric spectrum by chirality. There is no zero mode by uniformization, conformal covariance and the positive scalar curvature of the round sphere.

We use the integrated Schrödinger–Lichnerowicz formula, including its asymptotic boundary term [BC, (8.10), (11.9), (11.13), with zero extrinsic curvature]. For a spinor equal to an asymptotically constant spinor of length $s$ plus a correction in the completion $\mathcal H_k$ of compactly supported smooth spinors up to the boundary for the norm $\|\nabla^k\cdot\|_{L^2}$, it reads
\[
 \int_M (|\nabla^k\psi|^2-|D_k\psi|^2)\,dV_k
                          =4\pi m_k s^2+B(\psi).                     \tag{4}
\]
Here the reference spinor is constant in the standard asymptotic orthonormal frame outside a compact set and zero near $S$. Formula (4) follows first with compactly supported corrections and extends by density. The trace is continuous into $H^{1/2}$ by local $H^1$ control from the weighted Poincaré inequality [BC, Theorem 9.5], and the boundary first-order quadratic form is continuous there. The reference spinor has square-integrable covariant derivative by the asymptotic decay.

Let $\lambda=\lambda_1^+(\mathcal D_{q^2\beta})$. Under the fiberwise isometric spinor identifications for conformal metrics write $\phi=q^{-1/2}\psi|_S$. Two-dimensional conformal covariance gives
\[
 \mathcal D_{q^2\beta}\phi=q^{-3/2}\mathcal D_\beta(\psi|_S),\qquad
 B(\psi)=\int_S\big(\operatorname{Re}\langle\mathcal D_{q^2\beta}\phi,\phi\rangle
                                    +|\phi|^2\big)\,dA_{q^2\beta}.
\]
Impose that $\phi$ have zero positive spectral projection for $\mathcal D_{q^2\beta}$. Then $B(\psi)\le(1-\lambda)\|\phi\|_{L^2(q^2\beta)}^2$.

We justify solvability for a prescribed unit spinor at infinity if $\lambda\ge1$. Extend $q$ to a smooth positive function $Q$ on $M$, equal to one off a compact set. Put $\widehat k=Q^2 k$. In the hatted metric take the ordinary homogeneous Atiyah–Patodi–Singer condition $P_+\phi|_S=0$ for the positive spectral projection just used. Define
\[
 \mathcal X=\{\phi\in\mathcal H_{\widehat k}:P_+\phi|_S=0\}.
\]
We recall precisely why $D_{\widehat k}:\mathcal X\to L^2(\widehat k)$ is Fredholm of index at least zero. Theorems 8.7 and 8.8 of [BC] apply to the ordinary Dirac operator with this spectral condition. In detail, the smooth coefficients and compact smooth boundary satisfy the local regularity hypotheses of §8, using the intrinsic spectral projection (2.13). The metric spin connection satisfies the weighted Poincaré inequality of Theorem 9.5. The scalar curvature and all changes of the end data for the hatted metric relative to $k$ are supported in a compact set. The estimate (8.7) with a compactly supported lower-order error follows from (8.10) as discussed immediately after it for arbitrary bounded boundary mean curvature. Equivalently, for the homogeneous condition the tangential Dirac form is nonpositive, and the remaining trace $L^2$ term is bounded by an arbitrarily small multiple of the gradient norm squared plus a compact local $L^2$ error by the collar trace inequality. The inhomogeneous estimate adds the squared $H^{1/2}$ norm of the positive projection via the spectral decomposition. These errors meet (8.13), and the zero-order difference from the metric Dirac principal part in covariant form is zero. Clifford multiplication by the normal exchanges the two spectral subspaces, so the adjoint boundary condition is the same [BC, §2]. Thus the same estimates hold for the adjoint. Theorem 8.7 gives finite kernel and closed range, also on setting the boundary datum to zero. Theorem 8.8 identifies the orthogonal complement of the range for zero boundary datum with the $L^2$ solutions in $\mathcal H_{\widehat k}$ of the adjoint homogeneous problem. This space is a subspace of the kernel on $\mathcal X$. This proves the index assertion without requiring every element of the energy kernel to be in $L^2$.

Now use
\[
             L=Q^{1/2}D_{\widehat k} Q^{-1/2}
               =D_{\widehat k}-\tfrac12\operatorname{cl}_{\widehat k}(d\log Q)
                    \quad\text{on }\mathcal X .
\]
This is a compact perturbation by local $H^1$ control and Rellich compactness. It is Fredholm of the same index. Three-dimensional conformal covariance
$D_{\widehat k}(Q^{-1}\psi)=Q^{-2}D_k\psi$ identifies $L\phi=0$ with $D_k\psi=0$ for $\psi=Q^{1/2}\phi$. Multiplication and the spinor identification are isomorphisms of energy spaces because they are unchanged near infinity and bounded in both directions on compact sets with bounded derivatives. If $\lambda\ge1$, (4) with $s=0$ implies every homogeneous solution has zero energy, hence is zero. Thus $L$ is onto. For a reference spinor $\phi_\infty$ as above of asymptotic length one, solve $L\chi=-L\phi_\infty$ in $\mathcal X$. The source belongs to $L^2$. Then $\psi=Q^{1/2}(\phi_\infty+\chi)$ is harmonic with the required boundary condition. Formula (4) with $s=1$ gives $0\le\int|\nabla^k\psi|^2\le4\pi m_k<0$. This contradiction proves the lemma. $\square$

Apply Lemma 2 to
\[
                  k=((1+G)/2)^4g .
\]
It is smooth, scalar flat and complete up to $S^2$, has ADM mass $m-C<0$ by (1), and is spin since the exterior is diffeomorphic to the Euclidean exterior. The conformal law for $k=V^4g$ is $H_k=V^{-2}(H+4V^{-1}NV)$. Thus $\beta=\gamma/16$ and $H_k/2=4w$. We have proved
\[
                       0<\lambda_1^+(D_{w^2\gamma})<1 .               \tag{5}
\]

## 3. Approximation by a round factor

By uniformization use fixed coordinates on the sphere with $\gamma=\ell^2\sigma$, $\ell>0$ smooth. A **round factor** here is the positive function $\rho$ for which $\rho^2\gamma=T^*\sigma$ with $T$ an orientation-preserving conformal automorphism of the sphere. In particular $E\rho^2=1$.

We use the stability theorem of Wang and Zhang [WZ, Theorem 1.1, dimension two]. In our normalization, for a smooth spinor $\psi$,
\[
 (E|D_\gamma\psi|^{4/3})^{3/2}
 - E\operatorname{Re}\langle D_\gamma\psi,\psi\rangle
 \ \ge\ k_* \inf_{\varphi\in\mathcal M}
                  (E|D_\gamma(\psi-\varphi)|^{4/3})^{3/2},           \tag{6}
\]
where $k_*>0$. The nonzero optimizers are the conformal transports of round $-1/2$-Killing spinors. For clarity, the theorem on $\sigma$ has coefficient $\sqrt{4\pi}$ before the unnormalized pairing. Dividing by $(4\pi)^{3/2}$ gives (6). Under $\beta\mapsto r^2\beta$ a spinor transforms as $\xi\mapsto r^{-1/2}\xi$ and its Dirac derivative as $D\xi\mapsto r^{-3/2}D\xi$. Both integrals are invariant, including the derivative of a difference. This proves the stated version by uniformization, with no dependence on $\ell$. For each optimizer
\[
                         |D_\gamma\varphi|^{2/3}=s\rho,\qquad s>0,   \tag{7}
\]
since a round Killing spinor has constant positive length and Dirac eigenvalue one, and pulling back before conformal transport replaces $\sigma$ by $T^*\sigma$. All identifications use the unique sphere spin structure.

**Lemma 3.** For $w>0$ satisfying (5) and $Ew^2\le1+\epsilon$, there are a continuous nonnegative $f$ with $Ef^2=1$ and a function $b=s\rho$ as in (7) such that
\[
    E(w-f)^2\le\epsilon,\qquad
    D=E(f-b)^2,\qquad D^3\le L\epsilon^2,\qquad L=4/k_*^2 .          \tag{8}
\]

**Proof.** Take a first positive eigenspinor of $w^2\gamma$ with eigenvalue $\lambda$. Transport back to $\gamma$ and rescale by a constant so that
\[
 D_\gamma\psi=\lambda w\psi,\qquad
 f=|D_\gamma\psi|^{2/3},\qquad Ef^2=1.
\]
This normalization exists because the eigenspinor is nonzero and $\lambda>0$. Put $J=E(f^3/w)$. The pairing in (6) equals $J/\lambda$. Thus $0\le J\le\lambda<1$. The algebraic identity
\[
 w^2+2f^3/w-3f^2-(w-f)^2=2f(w-f)^2/w\ge0
\]
gives $0\le E(w-f)^2\le\epsilon-2(1-J)$, hence $1-J\le\epsilon/2$. The deficit in (6) is $1-J/\lambda\le1-J$. Choose an optimizer $\varphi$ for which the quantity being minimized in (6) is at most $2(1-J)/k_*$. This is possible since $1-J>0$. Set $b=|D_\gamma\varphi|^{2/3}$. The triangle inequality and subadditivity of $r^{2/3}$ for $r\ge0$ give $|f-b|^2\le |D_\gamma(\psi-\varphi)|^{4/3}$. Cubing the integral bound proves (8), with slack. $\square$

## 4. Uniform separation, including concentration

**Lemma 4.** If $\gamma$ is non-round, there exists $\delta_\gamma>0$ such that for every $b=s\rho$ as in (7) and every $c>0$,
\[
                E\min\{b^2,(b-c)^2\}\ \ge\ \delta_\gamma E b^2.    \tag{9}
\]

**Proof.** Write points of the unit sphere as unit vectors in $\mathbb R^3$. Up to postcomposition by a rotation the conformal maps are
\[
 T_p x=\frac{d x+(1+(p\cdot x)/(1+d))p}{1+p\cdot x},\qquad
 |p|<1,\qquad d=\sqrt{1-|p|^2}.
\]
Indeed the Möbius description of the conformal group and singular value decomposition of a determinant-one complex matrix give a rotation, a positive stereographic dilation and a rotation. Moving the second rotation past the dilation changes its axis. For $p=r e_3$ the formula has third component $(x_3+r)/(1+rx_3)$ and first two components $d(x_1,x_2)/(1+rx_3)$. In stereographic coordinates $(x_1,x_2)/(1-x_3)$ this is the dilation by $d/(1-r)$, ranging over all positive factors for $-1<r<1$. The round line element $2|dz|/(1+|z|^2)$ gives the length factor $d/(1+p\cdot x)$, and $T_{-p}=T_p^{-1}$. Rotating the axis proves the formulas for every $p$. In particular for $y=T_px$ we have
\[
        \rho(x)=\frac{d}{(1+p\cdot x)\ell(x)}
               =\frac{1-p\cdot y}{d\ell(T_{-p}y)},\qquad
        \rho^2\,dA_\gamma=T_p^*dA_\sigma.
\]

Choose $M_0=2/\min\ell$. Define
\[
      Z(p,y)=\frac{1-p\cdot y}{M_0\ell(T_{-p}y)}\quad (|p|<1).
\]
On $|p|=1$ put $Z(p,y)=(1-p\cdot y)/(M_0\ell(-p))$. This is continuous on the closed ball times $S^2$. Indeed at a boundary pair with $y\ne p$, the inverse formula converges to $-p$, and at $y=p$ use $0\le Z\le(1-p\cdot y)/2$. Thus $0\le Z\le1$. Each function $Z(p,\cdot)$ is nonconstant. On the parameter boundary it takes both zero and a positive value. In the interior, constancy would make $\rho$ constant, hence $\gamma$ round.

Let $E_0$ denote integration against $dA_\sigma/(4\pi)$. The continuous function $(p,r)\mapsto E_0(Z(p,\cdot)-r)^2$ on the closed unit ball times $[0,1]$ has a positive minimum $\delta_\gamma$. A zero would give constancy by continuity and full support. For an actual map let $t=cd/(s M_0)$. Then $cZ(p,T_p x)=t b(x)$. For $0<z\le1$ and $t\ge0$,
\[
            (z-\min(t,1))^2\le \min\{1,(1-t/z)^2\}.
\]
In fact clipping $t$ to $[0,1]$ decreases distance to $z$, and $1/z\ge1$. Multiply by $b^2$ and change variables using $b^2\,dA_\gamma=s^2 T_p^*dA_\sigma$. This gives (9) since $Eb^2=s^2$. In particular the bound survives $|p|\to1$, with no restrictions on $s$ or $c$. $\square$

## 5. Conclusion and a threshold

Write $g_c(r)=\min(r^2,(r-c)^2)$. Choosing the closer of $0,c$ to $a$ and squaring the telescoping sum of four differences gives
\[
             g_c(b)\le 4\big((b-f)^2+(f-w)^2+(w-a)^2+g_c(a)\big).
\]
Combine Lemmas 1, 3 and 4 to get
\[
       \delta_\gamma Eb^2\le 4(D+38\epsilon),\qquad
       1=Ef^2\le2D+2Eb^2,\qquad D^3\le L\epsilon^2.                  \tag{10}
\]
For explicit choices in terms of the constants of the proof, let
\[
 r_*=\min(1/4,\delta_\gamma/32),\quad
 \eta=\min(1,\delta_\gamma/1216,r_*^3/L),\quad
 h_\gamma=\min(1,\eta/8).
\]
If $0\le x<h_\gamma$, then $\epsilon=4x+4x^2<\eta$. Hence $D<r_*$ since $\epsilon^2\le\epsilon$, and $Eb^2\ge1/4$. But $4(D+38\epsilon)<\delta_\gamma/4$, contradicting (10). This proves the theorem. The constant in [WZ] is existential. No numerical value of the optimal threshold is asserted.

## 6. Relation to the original obstruction

In [A, Theorem 3.5, pp. 14–19 of the arXiv version, with the contact argument on p. 427 of the journal version], the exterior of an outer-minimizing boundary has a Schwarzschild limit by the compactness and uniqueness argument. In the general case Anderson passes to the minimizing hull and uses the contact interior $U_i$. The decisive invocation is on p. 15 just before (3.9), referring back to the contradiction on p. 14. For a fixed metric, if one knows at contact points $p_i$ that $K_\gamma(p_i)\to K_*>0$, $|dK_\gamma(p_i)|\to0$ and $|\nabla^2 K_\gamma(p_i)|\to0$, a limit point is a degenerate critical point. In the outer-minimizing case roundness on the whole boundary already contradicts the fixed non-round data. In the hull case a round open patch would pass the local test. The subsequent rescaling in [A] aims to bound curvature on the exterior of the hull, with flat boundary and flat ambient geometry in the proposed blow-up limit. We require no convergence at the seam or on discarded parts of the exterior.

For a sign check, let $A^\circ$ denote the trace-free second fundamental form, $q_u=Nu$. The Gauss and static equations give
\[
 \Delta_\gamma u+Hq_u=(K_\gamma+\tfrac12|A^\circ|^2-\tfrac14H^2)u.
\]
In fact $-2\operatorname{Ric}(N,N)=2K_\gamma+|A|^2-H^2$ and $\nabla^2u(N,N)=-\Delta_\gamma u-Hq_u$. This agrees with [A, (5.3)] and [Mi, Lemma 1]. On a Schwarzschild sphere of areal radius $R$, $u=\sqrt{1-2m/R}$, $H=2u/R$, $q_u=m/R^2$ and $K=1/R^2$. Taking $m\uparrow R/2$ with $R$ fixed gives exactly the round exception. In the general proof $G$ and $u$ are different functions. There is no assumption that the boundary values of $u$ become uniformly small, or that the given boundary is itself minimizing.

## References and scope of verification

The comparison and stability theorems used above are external mathematical results. The following references specify the versions and parts used.

- [A] M. T. Anderson, *The Bartnik quasi-local mass conjectures*, arXiv:2308.01202v1, DOI 10.4310/BPAM.2024.v1.n2.a1.
- [A0] M. T. Anderson, *On the structure of solutions to the static vacuum Einstein equations*, arXiv:gr-qc/0001018.
- [BC] R. Bartnik and P. T. Chruściel, *Boundary value problems for Dirac-type equations, with applications*, arXiv:math/0307278v1, especially §§2, 8, 9, 11.
- [M] P. Miao, *Mass, capacitary functions, and the mass-to-capacity ratio*, arXiv:2207.03467v4.
- [M2] P. Miao, *Implications of some mass-capacity inequalities*, arXiv:2307.06428.
- [Mi] P. Miao, *A remark on boundary effects in static vacuum initial data sets*, arXiv:gr-qc/0504081.
- [R] N. Robbins, *Zero area singularities in general relativity and inverse mean curvature flow*, arXiv:1008.1781.
- [WZ] G. Wang and M. Zhang, *Stability of spinorial Sobolev inequalities on the sphere*, Adv. Math. 505, 111318 (2026), DOI 10.1016/j.aim.2026.111318 (arXiv:2508.09047v2), Theorem 1.1 and (1.3).

Additional papers consulted for context and priority, grouped by subject, follow. The proof uses no additional conclusions from these papers.

- Anderson–Khuri, arXiv:0909.4550, Anderson, arXiv:1507.05887 and arXiv:1903.03822, Anderson–Jauregui, arXiv:1611.08755, for compactness, scaling the prescribed mean curvature, the outer-minimizing obstruction and immersed boundaries.
- Huang–Martin–Miao, arXiv:1706.03734, and Reiris, arXiv:1806.00818 and arXiv:1806.00819, for minimal surfaces and horizon classification.
- Bray–Miao, arXiv:0707.3337, Oronzio, arXiv:2208.06688, Harvie–Wang, arXiv:2305.08570, and Jauregui, arXiv:2602.12383, for capacity and static inequalities.
- Hijazi–Montiel–Zhang, arXiv:math/0012262, Hijazi–Montiel, arXiv:1502.04859, and Raulot, arXiv:2009.09652, for boundary Dirac methods.
- An–Huang, arXiv:2103.15887, arXiv:2206.00079 and arXiv:2609.28101, Alexakis–An–Ellithy–Huang, arXiv:2411.02802, and Ellithy, arXiv:2411.02801 and arXiv:2509.03478, for local extension and stability results.
- McCormick, arXiv:2401.05128, Escobar-Diaz–Stevens, arXiv:2403.11372, McCormick–Wolff, arXiv:2602.13096, Andersson–Khuri–Mars–Simon, arXiv:2606.07781, Ellithy–Kakkat–McCormick, arXiv:2611.33076, for related surveys, approximations, spacetime data and fill-ins.
- Hirsch–Huang, arXiv:2510.10306, Chau–Han, arXiv:2606.21816, and Wang–Wei, arXiv:2609.13999, for ADM minimizers, collar extensions, and fill-ins.
- Raulot, arXiv:2501.13427, Bi–Zhu, arXiv:2511.13215, Bi, arXiv:2609.08579, and Dai, arXiv:2612.25842, for comparisons involving harmonic or spinorial capacity.

The companion Lean file proves the integral obstruction on compact metric measure spaces and the reduction lemmas specified there. In its notation $X$ carries $dA_\gamma/(4\pi)$, $Y$ carries $dA_\sigma/(4\pi)$, $P$ is the closed parameter ball and $Z$ is the function of §4. The parameter $k$ of the Lean theorem is $k_*/2$. The fields in the final Lean theorem have the integral and transformation properties proved above. The smooth geometric construction of the fields, the Dirac Fredholm theory, and the cited external inequalities are supplied by the mathematical argument and references. They are outside the kernel-checked portion.
