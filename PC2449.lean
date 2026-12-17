import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra

/- PC-2449. Integral rigidity on a fixed boundary. Measures in the application
   are divided by 4π. The inputs from mass comparison, the Dirac spectral
   problem, and spinorial stability are explicit hypotheses, not new axioms. -/
open MeasureTheory
noncomputable section
namespace PC2449
set_option maxHeartbeats 800000
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem fint {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- Push the square distance to {0,c} through the round area map.
def gap (c b : ℝ) : ℝ := min (b^2) ((b-c)^2)

theorem round_transfer {z t b c : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (ht : 0 ≤ t) (hc : c*z = t*b) :
    b^2 * (z - min t 1)^2 ≤ gap c b := by
  have h1 : (z - min t 1)^2 ≤ 1 := by
    have ha : 0 ≤ min t 1 := le_min ht (by norm_num)
    have hq := min_le_right t (1:ℝ)
    nlinarith [mul_nonneg (show 0 ≤ 1 - (z - min t 1) by linarith)
      (show 0 ≤ 1 + (z - min t 1) by linarith)]
  have h2 : (z - min t 1)^2 ≤ (z - t)^2 := by
    rcases le_total t 1 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t+1-2*z by linarith)]
  unfold gap
  refine le_min (by simpa using mul_le_mul_of_nonneg_left h1 (sq_nonneg b)) ?_
  calc
    _ ≤ b^2 * (z-t)^2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
    _ = (b-c)^2 * z^2 := by rw [← mul_pow, ← mul_pow]; congr 1; linarith
    _ ≤ (b-c)^2 := by nlinarith [mul_nonneg (sq_nonneg (b-c)) (show 0 ≤ 1-z^2 by nlinarith)]

variable {Y P : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [MetricSpace P] [CompactSpace P] [Nonempty P]
  {ν : Measure Y} [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]

/-- Compactification of the inverse stereographic dilations. The parameter
includes the degenerate maps. Only continuity and nonconstancy are used. -/
theorem compact_gap (ν : Measure Y) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (Z : P → Y → ℝ) (hZ : Continuous Z.uncurry)
    (hn : ∀ p, ∃ x y, Z p x ≠ Z p y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : P) (t : ℝ), 0 ≤ t →
      δ ≤ ∫ y, (Z p y - min t 1)^2 ∂ν := by
  let Q := P × Set.Icc (0:ℝ) 1
  let F : Q → Y → ℝ := fun q y => (Z q.1 y - q.2.val)^2
  have hc : Continuous F.uncurry := by
    have hk : Continuous (fun r : Q × Y => Z r.1.1 r.2) :=
      hZ.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (hk.sub (continuous_subtype_val.comp continuous_fst.snd)).pow 2
  have hi : Continuous (fun q => ∫ y, F q y ∂ν) := by
    simpa using continuous_parametric_integral_of_continuous
      (μ := ν) hc (isCompact_univ (X := Y))
  have hne : (Set.univ : Set Q).Nonempty :=
    ⟨(Classical.arbitrary P, ⟨0, by constructor <;> norm_num⟩), Set.mem_univ _⟩
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn hne hi.continuousOn
  refine ⟨∫ y, F q y ∂ν, ?_, fun p t ht =>
    hq (Set.mem_univ ((p, ⟨min t 1, le_min ht (by norm_num), min_le_right _ _⟩) : Q))⟩
  have hfc : Continuous (F q) := hc.comp (continuous_const.prodMk continuous_id)
  have he : ∃ y, F q y ≠ 0 := by
    by_contra! h
    obtain ⟨x,y,hxy⟩ := hn q.1
    have hz : ∀ z, Z q.1 z = q.2.val := fun z =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h z))
    exact hxy ((hz x).trans (hz y).symm)
  obtain ⟨y,hy⟩ := he
  exact integral_pos_of_integrable_nonneg_nonzero hfc (fint hfc) (fun _ => sq_nonneg _) hy

theorem mass_moment {A m C I : ℝ} (hA : 0 < A) (hC : A = 2*C)
    (hm : m ≤ C) (hI : (2*C-m)^2 ≤ C^2 * I^3) : 1 ≤ I := by
  have hp : 0 < C := by linarith
  have hi : C^2 * 1 ≤ C^2 * I^3 := by nlinarith [sq_nonneg (C-m)]
  have h3 : 1 ≤ I^3 := le_of_mul_le_mul_left hi (by positivity)
  by_contra! hh
  nlinarith [mul_pos (show 0 < 1-I by linarith)
    (show 0 < I^2+I+1 by nlinarith [sq_nonneg (I+1/2)])]

theorem moment_point {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    gap c (c*v^3) ≤ 36 * ((c*v^3)^2 + 2*c*(c*v^3) - 3*(c*v^2)^2) := by
  have he : (c*v^3)^2 + 2*c*(c*v^3) - 3*(c*v^2)^2 =
      (c^2 * v^3) * ((v-1)^2 * (v+2)) := by ring
  rw [he]
  unfold gap
  by_cases hl : v ≤ 1/2
  · refine le_trans (min_le_left _ _) ?_
    have hv2 : v^2 ≤ 1/4 := by nlinarith
    have hv3 : v^3 ≤ 1/8 := by nlinarith
    have hh : v^3 ≤ 36*((v-1)^2*(v+2)) := by nlinarith [mul_nonneg (sq_nonneg (v-1)) hv.le]
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ c^2*v^3 by positivity) using 1 <;> ring
  · refine le_trans (min_le_right _ _) ?_
    have he' : (c*v^3-c)^2 = c^2*(v-1)^2*(v^2+v+1)^2 := by ring
    rw [he']
    have hi : (v^2+v+1)^2 ≤ 36*(v^3*(v+2)) := by
      have ha : 0 ≤ (v-1/2)*v^3 := by exact mul_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ (v-1/2)*v^2 := by exact mul_nonneg (by linarith) (by positivity)
      have hd : 0 ≤ (v-1/2)*v := mul_nonneg (by linarith) hv.le
      nlinarith
    convert mul_le_mul_of_nonneg_left hi (show 0 ≤ c^2*(v-1)^2 by positivity) using 1; ring

theorem spin_point {w f : ℝ} (hw : 0 < w) (hf : 0 ≤ f) :
    (w-f)^2 ≤ w^2 + 2*(f^3/w) - 3*f^2 := by
  field_simp
  nlinarith [mul_nonneg hf (sq_nonneg (w-f))]

-- The analytic estimates are inequalities of genuine Bochner integrals.
theorem capacity_estimate {a v : X → ℝ} {c ε : ℝ}
    (ha : Continuous a) (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hc : 0 < c) (he : ∀ x, a x = c*(v x)^3)
    (hn : c * (∫ x, a x ∂μ) = 1)
    (hu : (∫ x, (a x)^2 ∂μ) ≤ 1+ε)
    (hl : 1 ≤ ∫ x, (c*(v x)^2)^2 ∂μ) :
    (∫ x, gap c (a x) ∂μ) ≤ 36*ε := by
  have hi : (∫ x, gap c (a x) ∂μ) ≤
      ∫ x, 36*((a x)^2+2*c*a x-3*(c*(v x)^2)^2) ∂μ := by
    refine integral_mono (fint (by unfold gap; fun_prop)) (fint (by fun_prop)) ?_
    intro x
    dsimp only
    rw [he x]
    exact moment_point hc (hp x)
  rw [integral_const_mul, integral_sub (fint (by fun_prop)) (fint (by fun_prop)),
    integral_add (fint (by fun_prop)) (fint (by fun_prop)),
    integral_const_mul, integral_const_mul] at hi
  linarith

theorem spin_estimate {w f : X → ℝ} {ε ev : ℝ}
    (hw : Continuous w) (hf : Continuous f) (hp : ∀ x, 0 < w x)
    (hn : ∀ x, 0 ≤ f x) (hu : (∫ x, (w x)^2 ∂μ) ≤ 1+ε)
    (h2 : (∫ x, (f x)^2 ∂μ) = 1)
    (hev : ev ≤ 1) (h3 : (∫ x, (f x)^3/w x ∂μ) ≤ ev) :
    (∫ x, (w x-f x)^2 ∂μ) ≤ ε ∧
    1-ε ≤ ∫ x, (f x)^3/w x ∂μ := by
  have hd : Continuous (fun x => (f x)^3 / w x) :=
    (hf.pow _).div hw (fun x => (hp x).ne')
  have hi : (∫ x, (w x-f x)^2 ∂μ) ≤
      ∫ x, (w x)^2 + 2*((f x)^3/w x) - 3*(f x)^2 ∂μ := by
    exact integral_mono (fint (by fun_prop))
      (fint (((hw.pow _).add (continuous_const.mul hd)).sub (continuous_const.mul (hf.pow _))))
      (fun x => spin_point (hp x) (hn x))
  have hd' : ∀ x, w x ≠ 0 := fun x => (hp x).ne'
  rw [integral_sub (fint (by fun_prop (disch := exact hd' _))) (fint (by fun_prop)),
    integral_add (fint (by fun_prop)) (fint (by fun_prop (disch := exact hd' _))),
    integral_const_mul, integral_const_mul] at hi
  have h0 : 0 ≤ ∫ x, (w x-f x)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  constructor <;> linarith

-- Pointwise transfer to a round factor of arbitrary scale.
theorem four_terms (b f w a c : ℝ) :
    gap c b ≤ 4*((f-b)^2 + (w-f)^2 + (w-a)^2 + gap c a) := by
  have h (r : ℝ) : (b-r)^2 ≤ 4*((f-b)^2+(w-f)^2+(w-a)^2+(a-r)^2) := by
    nlinarith [sq_nonneg ((b-f)-(f-w)), sq_nonneg ((w-a)-(a-r)),
      sq_nonneg ((b-w)-(w-r))]
  unfold gap
  rcases le_total (a^2) ((a-c)^2) with h'|h'
  · rw [min_eq_left h']
    exact le_trans (min_le_left _ _) (by simpa using h 0)
  · rw [min_eq_right h']
    exact le_trans (min_le_right _ _) (h c)

theorem combine {a w f b : X → ℝ} {c ε D : ℝ}
    (ha : Continuous a) (hw : Continuous w) (hf : Continuous f) (hb : Continuous b)
    (h1 : (∫ x, gap c (a x) ∂μ) ≤ 36*ε)
    (h2 : (∫ x, (w x-a x)^2 ∂μ) ≤ ε)
    (h3 : (∫ x, (w x-f x)^2 ∂μ) ≤ ε)
    (h4 : (∫ x, (f x-b x)^2 ∂μ) ≤ D) :
    (∫ x, gap c (b x) ∂μ) ≤ 4*(D + 38*ε) ∧
    1*(∫ x, (f x)^2 ∂μ) ≤ 2*D + 2*(∫ x, (b x)^2 ∂μ) := by
  constructor
  · have hi : (∫ x, gap c (b x) ∂μ) ≤
        ∫ x, 4*((f x-b x)^2+(w x-f x)^2+(w x-a x)^2+gap c (a x)) ∂μ :=
      integral_mono (fint (by unfold gap; fun_prop)) (fint (by unfold gap; fun_prop))
        (fun x => four_terms _ _ _ _ _)
    rw [integral_const_mul, integral_add (fint (by fun_prop)) (fint (by unfold gap; fun_prop)),
      integral_add (fint (by fun_prop)) (fint (by fun_prop)),
      integral_add (fint (by fun_prop)) (fint (by fun_prop))] at hi
    linarith
  · have hi : (∫ x, (f x)^2 ∂μ) ≤ ∫ x, 2*(f x-b x)^2+2*(b x)^2 ∂μ := by
      refine integral_mono (fint (by fun_prop)) (fint (by fun_prop)) ?_
      intro x
      dsimp
      nlinarith [sq_nonneg (f x - 2*b x)]
    rw [integral_add (fint (by fun_prop)) (fint (by fun_prop)),
      integral_const_mul, integral_const_mul] at hi
    linarith

omit [CompactSpace Y] [BorelSpace Y] [CompactSpace P] [Nonempty P] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
theorem geometric_bound {Z : P → Y → ℝ} {δ t c : ℝ}
    {b : X → ℝ} (hb : Continuous b)
    (hgap : ∀ (p : P) (r : ℝ), 0 ≤ r → δ ≤ ∫ y, (Z p y - min r 1)^2 ∂ν)
    (p : P) (T : X → Y) (ht : 0 ≤ t) (hZ : Continuous Z.uncurry) (hT : Continuous T)
    (hz : ∀ x, 0 < Z p (T x) ∧ Z p (T x) ≤ 1)
    (he : ∀ x, c * Z p (T x) = t * b x)
    (hj : ∀ G : Y → ℝ, Continuous G →
      (∫ x, (b x)^2 * G (T x) ∂μ) = (∫ x, (b x)^2 ∂μ) * ∫ y, G y ∂ν) :
    (∫ x, (b x)^2 ∂μ)*δ ≤ ∫ x, gap c (b x) ∂μ := by
  let G := fun y => (Z p y - min t 1)^2
  have hg : Continuous G := by
    have h : Continuous (Z p) := hZ.comp (continuous_const.prodMk continuous_id)
    unfold G
    fun_prop
  calc
    _ ≤ (∫ x, (b x)^2 ∂μ) * ∫ y, G y ∂ν :=
      mul_le_mul_of_nonneg_left (hgap p t ht) (integral_nonneg fun _ => sq_nonneg _)
    _ = _ := (hj G hg).symm
    _ ≤ _ := integral_mono (fint (by fun_prop)) (fint (by unfold gap; fun_prop))
      (fun x => round_transfer (hz x).1 (hz x).2 ht (he x))

-- Weighted APS argument, after the standard Fredholm index comparison.
-- ker and energy denote, respectively, the transformed homogeneous kernel
-- condition and the connection energy of the spinor in the original metric.
theorem negative_mass_spectral_test {U : Type*} [Zero U] {m ev : ℝ}
    (ker : U → Prop) (energy : U → ℝ) (hm : m < 0)
    (hp : ∀ u, 0 ≤ energy u) (hdef : ∀ u, energy u = 0 → u = 0)
    (hgreen : ∀ u, ker u → ∃ d : ℝ, 0 ≤ d ∧ energy u ≤ (1-ev)*d)
    (hFred : (∀ u, ker u → u = 0) →
      ∃ e d : ℝ, 0 ≤ e ∧ 0 ≤ d ∧ e ≤ m + (1-ev)*d) : ev < 1 := by
  by_contra! h
  have hz : ∀ u, ker u → u = 0 := by
    intro u hu
    obtain ⟨d,hd,he⟩ := hgreen u hu
    exact hdef u (le_antisymm (he.trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd)) (hp u))
  obtain ⟨e,d,he,hd,hg⟩ := hFred hz
  linarith [mul_nonpos_of_nonpos_of_nonneg (show 1-ev ≤ 0 by linarith) hd]

theorem choose_scale {δ L : ℝ} (hd : 0 < δ) (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε D : ℝ, 0 ≤ ε → ε < η → D^3 ≤ L*ε^2 →
      D < 1/4 ∧ 4*(D+38*ε) < δ/4 := by
  let r := min (1/4:ℝ) (δ/32)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min 1 (min (δ/1216) (r^3/L)), by positivity, ?_⟩
  intro ε D h0 hε h
  rw [lt_min_iff, lt_min_iff] at hε
  have hb := (lt_div_iff₀ hL).mp hε.2.2
  have hc : D^3 < r^3 := lt_of_le_of_lt h (by
    nlinarith [mul_nonneg hL.le (show 0 ≤ ε-ε^2 by nlinarith [hε.1])])
  have hD : D < r := by
    by_contra! hge
    have := pow_le_pow_left₀ hr.le hge 3
    linarith
  have ht : D < 1/4 ∧ D < δ/32 := lt_min_iff.mp hD
  exact ⟨ht.1, by linarith [ht.2,hε.2.1]⟩

/-- An admissible collection of boundary fields. 'comparison' is the scalar
ZAS inequality, equivalently Miao applied to harmonic data v. 'stability'
comes from Wang–Zhang, and 'area' is the Jacobian change of variables. -/
structure Fields (μ : Measure X) (ν : Measure Y) (Z : P → Y → ℝ) (L ε : ℝ) where
  a : X → ℝ
  w : X → ℝ
  v : X → ℝ
  f : X → ℝ
  b : X → ℝ
  c : ℝ
  m : ℝ
  C : ℝ
  ev : ℝ
  p : P
  T : X → Y
  t : ℝ
  ca : Continuous a
  cw : Continuous w
  cv : Continuous v
  cf : Continuous f
  cb : Continuous b
  cT : Continuous T
  pc : 0 < c
  pv : ∀ x, 0 < v x
  pw : ∀ x, 0 < w x
  pf : ∀ x, 0 ≤ f x
  av : ∀ x, a x = c*(v x)^3
  cn : c*(∫ x, a x ∂μ) = 1
  flux : (∫ x, a x ∂μ) = 2*C
  negative : m - C < 0
  comparison : (2*C-m)^2 ≤ C^2*(∫ x, (c*(v x)^2)^2 ∂μ)^3
  boundA : (∫ x, (a x)^2 ∂μ) ≤ 1+ε
  boundW : (∫ x, (w x)^2 ∂μ) ≤ 1+ε
  smallH : (∫ x, (w x-a x)^2 ∂μ) ≤ ε
  normalization : (∫ x, (f x)^2 ∂μ) = 1
  spectral : ev ≤ 1
  sobolev : (∫ x, (f x)^3/w x ∂μ) ≤ ev
  stability : (∫ x, (f x-b x)^2 ∂μ)^3 ≤ L*(1-(∫ x, (f x)^3/w x ∂μ))^2
  pt : 0 ≤ t
  rangeZ : ∀ x, 0 < Z p (T x) ∧ Z p (T x) ≤ 1
  scale : ∀ x, c*Z p (T x) = t*b x
  area : ∀ G : Y → ℝ, Continuous G →
    (∫ x, (b x)^2 * G (T x) ∂μ) = (∫ x, (b x)^2 ∂μ) * ∫ y, G y ∂ν

theorem boundary_obstruction (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {Z : P → Y → ℝ} (hZ : Continuous Z.uncurry)
    (hn : ∀ p, ∃ x y, Z p x ≠ Z p y) {L : ℝ} (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε < η → IsEmpty (Fields μ ν Z L ε) := by
  obtain ⟨δ,hd,hg⟩ := compact_gap ν Z hZ hn
  obtain ⟨η,hη,hs⟩ := choose_scale hd hL
  refine ⟨η,hη,fun ε h0 hε => ⟨fun d => ?_⟩⟩
  have hA : 0 < ∫ x, d.a x ∂μ := pos_of_mul_pos_right (by rw [d.cn]; norm_num) d.pc.le
  have hI := mass_moment hA d.flux (sub_nonpos.mp d.negative.le) d.comparison
  have h1 := capacity_estimate d.ca d.cv d.pv d.pc d.av d.cn d.boundA hI
  obtain ⟨h3,h4⟩ := spin_estimate d.cw d.cf d.pw d.pf d.boundW d.normalization
    d.spectral d.sobolev
  have hD := d.stability.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (d.sobolev.trans d.spectral))
     (show 1 - (∫ x, (d.f x)^3/d.w x ∂μ) ≤ ε by linarith) 2) hL.le)
  obtain ⟨hD1,hD2⟩ := hs ε _ h0 hε hD
  obtain ⟨hi,hj⟩ := combine d.ca d.cw d.cf d.cb h1 d.smallH h3 le_rfl
  have hl := geometric_bound d.cb hg d.p d.T d.pt hZ d.cT d.rangeZ d.scale d.area
  have hmass : 1/4 ≤ ∫ x, (d.b x)^2 ∂μ := by linarith [d.normalization]
  linarith [mul_le_mul_of_nonneg_right hmass hd.le]


-- Ratios in Miao 7.3 after a general harmonic conformal change.
theorem miao_rescale {C m Cp mp I r : ℝ} (hC : 0 < C)
    (hI : 0 < I) (hCp : Cp = C*I) (hmp : mp = m-2*(C-Cp))
    (hm : m ≤ C) (hsq : r^2 = I) (hmi : 1 - mp/(2*Cp) ≤ r/2) :
    (2*C-m)^2 ≤ C^2*I^3 := by
  have hp : 0 < Cp := hCp.symm ▸ mul_pos hC hI
  have hs : 2*C-m ≤ Cp*r := by
    have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hmi
    have hu : 1-r/2 ≤ mp/(2*Cp) := by linarith
    have hz := (le_div_iff₀ (by positivity : 0 < 2*Cp)).mp hu
    linarith
  calc
    _ ≤ (Cp*r)^2 := pow_le_pow_left₀ (by linarith) hs 2
    _ = _ := by rw [mul_pow,hsq,hCp]; ring

theorem stability_transfer {J ev s D k : ℝ} (he : 0 < ev) (he' : ev ≤ 1)
    (hk : 0 < k) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (hWZ : k*s ≤ 1 - J/ev) (hD : D^3 ≤ s^2) :
    J ≤ ev ∧ D^3 ≤ (1/k^2)*(1-J)^2 := by
  have hu : J/ev ≤ 1 := by linarith [mul_nonneg hk.le hs]
  have hl : J ≤ J/ev := (le_div_iff₀ he).mpr (by nlinarith)
  have hb : k*s ≤ 1-J := by linarith
  refine ⟨by simpa using (div_le_iff₀ he).mp hu, hD.trans ?_⟩
  rw [div_mul_eq_mul_div, one_mul]
  apply (le_div_iff₀ (by positivity : 0 < k^2)).mpr
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

-- Uniform control of the scale-normalized inverse Möbius factor through
-- points at which the limiting fractional linear formula is undefined.
open Filter Topology
theorem extend_factor {S : Type*} [TopologicalSpace S]
    {F Z : S → ℝ} (hc : Continuous F)
    (hp : ∀ x, 0 ≤ Z x ∧ Z x ≤ F x)
    (hr : ∀ x, F x ≠ 0 → ContinuousAt Z x) : Continuous Z := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : F x = 0
  · have hz : Z x = 0 := le_antisymm ((hp x).2.trans h.le) (hp x).1
    change Tendsto Z (𝓝 x) (𝓝 (Z x))
    rw [hz]
    have hf : Tendsto F (𝓝 x) (𝓝 0) := h ▸ hc.continuousAt (x := x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun y => (hp y).1) (fun y => (hp y).2)
  · exact hr x h

-- The positive threshold is uniform even in the scale of the profiles.
theorem small_norm {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, 0 ≤ x → x < h →
      0 ≤ (1+2*x)^2-1 ∧ (1+2*x)^2-1 < η := by
  refine ⟨min 1 (η/8), by positivity, fun x hx h => ?_⟩
  rw [lt_min_iff] at h
  constructor <;> nlinarith [h.1,h.2]


/-- The L² obstruction on the original norm scale. The parameter k is
half the positive stability constant in the spinor inequality. -/
theorem fixed_boundary_gap (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {Z : P → Y → ℝ} (hZ : Continuous Z.uncurry)
    (hn : ∀ p, ∃ x y, Z p x ≠ Z p y) {k : ℝ} (hk : 0 < k) :
    ∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, 0 ≤ x →
      Nonempty (Fields μ ν Z (1/k^2) ((1+2*x)^2-1)) → h ≤ x := by
  obtain ⟨η,hη,hη'⟩ := boundary_obstruction μ ν hZ hn
    (show (0:ℝ) < 1/k^2 by positivity)
  obtain ⟨h,hh,hh'⟩ := small_norm hη
  refine ⟨h,hh,fun x hx d => le_of_not_gt fun hlt => ?_⟩
  have he := hh' x hx hlt
  exact (hη' _ he.1 he.2).false d.some

#print axioms fixed_boundary_gap

#print axioms miao_rescale
#print axioms stability_transfer
#print axioms extend_factor
#print axioms small_norm

#print axioms negative_mass_spectral_test
#print axioms compact_gap
#print axioms boundary_obstruction
end PC2449
