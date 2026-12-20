module

public import StationaryEnds.RiemannianAppendix.KernelJets
public import StationaryEnds.RiemannianAppendix.BlowdownLength
public import StationaryEnds.RiemannianAppendix.SmoothAverage

/-!
# Scaled normal charts for the regular cut

The close estimate for the average was obtained in the original
distance. Here the same scale is used for the covering radius, the
metric Lipschitz estimate and the derivative bounds in the normal lift.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Blowdown MetricConnection
open scoped ContDiff

namespace Kernel

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {p : X}
  {g : E3 → Bil3} {C : MetricConnection g} {δ R a D : ℝ}

def chart (A : C.Exponential Φ p) (a R : ℝ) (u : E3) := A.F ((a*R) • u)

theorem chart_smooth (A : C.Exponential Φ p) (a R : ℝ) :
    ContDiff ℝ ∞ (chart A a R) :=
  A.smooth.comp (contDiff_id.const_smul _)

theorem chart_zero (A : C.Exponential Φ p) (a R : ℝ) :
    Φ (chart A a R 0) = p := by simp [chart,A.base]

theorem chart_cover (A : C.Exponential Φ p) (hr : A.Reaches) (ha : 0 < a) (hR : 0 < R) :
    ball p (a*R) ⊆ (Φ ∘ chart A a R) '' closedBall 0 1 := by
  intro y hy
  obtain ⟨v,hv,ht⟩ := A.reach hr y
  have hp := mul_pos ha hR
  refine ⟨(a*R)⁻¹ • v, ?_, ?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp,mul_one,← ht]
    exact (mem_ball.mp hy).le
  · rw [Function.comp_apply,chart,smul_inv_smul₀ hp.ne',hv]

theorem chart_inverse_smooth {ψ : E3 → E3} {f : E3 → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hin : Function.Injective (fderiv ℝ ψ 0))
    (hf : ContDiffAt ℝ ∞ (f ∘ ψ) 0) : ContDiffAt ℝ ∞ f (ψ 0) := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ 0).toLinearMap hin).toContinuousLinearEquiv
  have hd : HasFDerivAt ψ (L : E3 →L[ℝ] E3) 0 :=
    (hs.differentiable (by simp) 0).hasFDerivAt
  have h₀ := hs.contDiffAt (x := 0)
  let B := h₀.localInverse hd (by simp)
  have hb : ContDiffAt ℝ ∞ B (ψ 0) := h₀.to_localInverse hd (by simp)
  have he : B (ψ 0) = 0 := h₀.localInverse_apply_image hd (by simp)
  have hi : (ψ ∘ B) =ᶠ[𝓝 (ψ 0)] id :=
    (h₀.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  rw [← he] at hf
  exact (hf.comp (ψ 0) hb).congr_of_eventuallyEq (hi.symm.fun_comp f)

variable [MeasurableSpace X] {μ : Measure X}

theorem chart_distance (A : C.Exponential Φ p) (h : Physical μ Φ g)
    (ha : 0 < a) (hR : 0 < R) (v : E3) :
    dist (Φ (chart A a R v)) p ≤ (a*R) * ‖v‖ := by
  simpa [chart, A.base, norm_smul, Real.norm_of_nonneg (mul_pos ha hR).le]
    using A.length h ((a*R) • v) 0 zero_le_one

theorem chart_data (A : C.Exponential Φ p) (h : Physical μ Φ g)
    (ha : 0 < a) (ha' : a ≤ 1) (hR : 0 < R) {o : X}
    (hp : dist p o < 2*R) (v : E3) (hv : v ∈ region) :
    dist (Φ (chart A a R v)) o / R ≤ 5 := by
  rw [div_le_iff₀ hR]
  have hu : ‖v‖ ≤ 3 := by simpa [mem_closedBall] using hv
  have hh := (dist_triangle (Φ (chart A a R v)) p o).trans
    (add_le_add (chart_distance A h ha hR v) hp.le)
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right ha' hR.le,
    mul_le_mul_of_nonneg_left hu (mul_pos ha hR).le])

theorem lift_speed {ψ : E3 → E3} {x : E3} (hR : 0 < R)
    (hb : ‖scaledPullback g R ψ x‖ ≤ D) (v : E3) :
    Real.sqrt (g (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x v)) ≤ Real.sqrt D * R * ‖v‖ := by
  have hh : scaledPullback g R ψ x v v ≤ D * ‖v‖^2 := by
    rw [sq,← mul_assoc]
    refine (le_abs_self _).trans (((scaledPullback g R ψ x v).le_opNorm v).trans ?_)
    exact mul_le_mul_of_nonneg_right (((scaledPullback g R ψ x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
  rw [scaledPullback_apply,inv_mul_le_iff₀ (by positivity)] at hh
  have hD := (norm_nonneg (scaledPullback g R ψ x)).trans hb
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,hh.trans_eq (by rw [mul_pow,mul_pow,Real.sq_sqrt hD];ring)⟩

theorem lift_lipschitz (h : Physical μ Φ g) (hR : 0 < R) {ψ : E3 → E3}
    (hs : ContDiff ℝ ∞ ψ) (hb : ∀ x ∈ centers, ‖scaledPullback g R ψ x‖ ≤ D)
    (x : E3) (hx : x ∈ closedBall (0:E3) 1) :
    ∀ᶠ y in 𝓝 x, dist (Φ (ψ y)) (Φ (ψ x)) ≤ Real.sqrt D * R * dist y x := by
  filter_upwards [ball_mem_nhds x one_pos] with y hy
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : chord x y t ∈ centers := by
    have hs' : dist (chord x y t) x ≤ dist y x := by
      rw [dist_eq_norm,chord,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1,
        ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    apply mem_ball.mpr
    linarith [dist_triangle (chord x y t) x 0,mem_closedBall.mp hx,mem_ball.mp hy]
  have hγ (t : ℝ) (_ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 (ψ ∘ chord x y) t :=
    ((hs.contDiffAt.of_le (by simp))).comp _ (by unfold chord; fun_prop)
  have h' := h.displacement hγ (C := Real.sqrt D * R * dist y x) (by
    intro t ht
    have hf := hs.differentiable (by simp) (chord x y t)
    rw [(hf.hasFDerivAt.comp_hasDerivAt t (chord_speed x y t)).deriv,dist_eq_norm]
    exact lift_speed hR (hb _ (hp t ht)) _)
  simpa [chord,add_comm x] using h'

variable [BorelSpace X] {P : Endpoint C} {o : X} (K : Kernel δ)

theorem lift_estimate (A : C.Exponential Φ p) (h : Physical μ Φ g)
    (ha : 0 < a) (ha' : a ≤ 1) (hR : 0 < R) (hp : dist p o < 2*R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (L : Transition P R δ (chart A a R))
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ}
    (he : ∀ q ∈ centers ×ˢ domain, JetAt k B (K.evaluate ∘ L.parameters) q) :
    let W := K.average P h hR hδ hd
    let f := W.f o ∘ Φ ∘ chart A a R
    ContDiffOn ℝ ∞ f centers ∧ ∀ j ≤ k, ∀ x ∈ centers,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * (5 * volume.real region) := by
  intro W f
  let u := fun z => dist (Φ (chart A a R z)) o / R
  have hu : Continuous u := ((Φ.continuous.comp (chart_smooth A a R).continuous).dist
    continuous_const).div_const _
  have hs : ContDiffOn ℝ ∞ (K.evaluate ∘ L.parameters) (centers ×ˢ domain) :=
    fun q hq => (he q hq).smooth.contDiffWithinAt
  have hb (j : ℕ) (hj : j ≤ k) (x : E3) (hx : x ∈ centers) (z : E3) (hz : z ∈ region) :
      ‖iteratedFDeriv ℝ j (K.evaluate ∘ L.parameters) (x,z)‖ ≤ B :=
    (he (x,z) ⟨hx,region_sub hz⟩).bound j hj
  have hm (z : E3) (hz : z ∈ region) : u z ≤ 5 := chart_data A h ha ha' hR hp z hz
  have hv (x : E3) (hx : x ∈ centers) :
      f x = ∫ z in region, u z * (K.evaluate ∘ L.parameters) (x,z) :=
    K.lifted_formula L h hR hδ hd o x hx
  exact integral_control (s := centers) (t := domain) (A := region)
    (f := f) (F := K.evaluate ∘ L.parameters) (u := u)
    isOpen_ball isOpen_ball (isCompact_closedBall _ _) region_sub
    hs hB hb hu (fun _ => div_nonneg dist_nonneg hR.le) hm hv

omit [MeasurableSpace X] [BorelSpace X] in
theorem physical_smooth (A : C.Exponential Φ p) {f : X → ℝ}
    (L : Transition P R δ (chart A a R))
    (hs : ContDiffOn ℝ ∞ (f ∘ Φ ∘ chart A a R) centers) :
    ContDiffAt ℝ ∞ (f ∘ Φ) (Φ.symm p) := by
  have hz : (0:E3) ∈ centers := mem_ball_self (by norm_num)
  have he : Φ.symm p = chart A a R 0 :=
    (congrArg Φ.symm (chart_zero A a R).symm).trans (Φ.symm_apply_apply _)
  rw [he]
  exact chart_inverse_smooth (chart_smooth A a R) (L.full _ hz)
    (hs.contDiffAt (isOpen_ball.mem_nhds hz))

def amount (D B : ℝ) := max (Real.sqrt D) (10 * (B * (5 * volume.real region)) + 11)

theorem amount_pos (D : ℝ) {B : ℝ} (hB : 0 ≤ B) : 0 < amount D B :=
  lt_max_of_lt_right (by positivity)

theorem build_at_scale (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (ha : 0 < a) (ha' : a ≤ 1)
    (A : ∀ x, C.Exponential Φ x) (hr : ∀ x, (A x).Reaches)
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : liftOrder ≤ k)
    (hl : ∀ x, R ≤ dist x o → dist x o < 2*R →
      ∃ L : Transition P R δ (chart (A x) a R),
        (∀ z ∈ centers, ‖scaledPullback g R (chart (A x) a R) z‖ ≤ D) ∧
        ∀ q ∈ centers ×ˢ domain, JetAt k B (K.evaluate ∘ L.parameters) q) :
    ∃ W : Smoothing o R a (amount D B), W.toAverage = K.average P h hR hδ hd ∧
      SmoothAverage C Φ W ∧ W.φ = (fun x => Φ ∘ chart (A x) a R) ∧
      ∀ x, R ≤ dist x o → dist x o < 2*R →
        Sard.Bound k (amount D B) (W.g o ∘ W.φ x) := by
  let V := K.average P h hR hδ hd
  let φ := fun x => Φ ∘ chart (A x) a R
  let q := fun x => R * Real.sqrt (C.gradientSq (V.f o ∘ Φ) (Φ.symm x))
  have hsm (x) (hx : R ≤ dist x o) (hx' : dist x o < 2*R) :
      ContDiffAt ℝ ∞ (V.f o ∘ Φ) (Φ.symm x) ∧
      Sard.Bound k (amount D B) (V.g o ∘ φ x) := by
    obtain ⟨L,_,he⟩ := hl x hx hx'
    have hh := K.lift_estimate (A x) h ha ha' hR hx' hδ hd L hB he
    refine ⟨physical_smooth (A x) L hh.1,?_⟩
    have hs := affine_bound isOpen_ball centers_sub hh.1 hh.2 10 11
    exact enlarge_bound hs (by simp [amount])
  have hg (x) (hx : R ≤ dist x o) (hx' : dist x o < 2*R) :
      SlopeAt (fun y => (V.g o y : Circle)) univ x (10 * q x / R) :=
    average_slope (A x) h (hr x) hR V ((hsm x hx hx').1.differentiableAt (by simp))
  have hp (x) (hx : R ≤ dist x o) (hx' : dist x o < 2*R)
      (z : E3) (hz : z ∈ closedBall (0:E3) 1) :
      ∀ᶠ y in 𝓝 z, dist (φ x y) (φ x z) ≤ amount D B * R * dist y z := by
    obtain ⟨_,hu,_⟩ := hl x hx hx'
    filter_upwards [lift_lipschitz h hR (chart_smooth (A x) a R) hu z hz] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le) dist_nonneg)
  have hb (x) (hx : R ≤ dist x o) (hx' : dist x o < 2*R) :
      Sard.Bound liftOrder (amount D B) (V.g o ∘ φ x) := by
    have hs := (hsm x hx hx').2
    exact ⟨fun z hz => (hs.smooth z hz).of_le (by exact_mod_cast hk),
      fun j hj => hs.norm j (hj.trans hk)⟩
  let W : Smoothing o R a (amount D B) :=
    ⟨V,K.average_continuous P h hR hδ hd o,q,hg,φ,
      fun x _ _ => chart_cover (A x) (hr x) ha hR,hp,hb⟩
  exact ⟨W,rfl,⟨fun x hx hx' => (hsm x hx hx').1,fun _ _ _ => rfl⟩,rfl,
    fun x hx hx' => (hsm x hx hx').2⟩

/-- The same constants apply at every scale. Smoothness and the Sard
bounds are conclusions of the radial average construction. -/
theorem uniform_smoothing (h : Physical μ Φ g) (P : Endpoint C)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (ha : 0 < a) (ha' : a ≤ 1)
    {c : ℝ} (hc : 0 < c) (hD : 1 ≤ D) {k : ℕ} (hk : liftOrder ≤ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ (o : X) (R : ℝ) (hR : 0 < R)
      (A : ∀ x, C.Exponential Φ x), (∀ x, (A x).Reaches) →
      (∀ x, R ≤ dist x o → dist x o < 2*R →
        ∃ L : Transition P R δ (chart (A x) a R), L.Control k c D) →
      ∃ W : Smoothing o R a M, W.toAverage = K.average P h hR hδ hd ∧
        SmoothAverage C Φ W ∧ W.φ = (fun x => Φ ∘ chart (A x) a R) ∧
        ∀ x, R ≤ dist x o → dist x o < 2*R → Sard.Bound k M (W.g o ∘ W.φ x) := by
  obtain ⟨B,hB,he⟩ := K.uniform_transition hc hD k
  refine ⟨amount D B,amount_pos _ hB,fun o R hR A hr hl =>
    K.build_at_scale h hR hδ hd ha ha' A hr hB hk ?_⟩
  intro x hx hx'
  obtain ⟨L,hL⟩ := hl x hx hx'
  exact ⟨L,fun z hz => (hL.metric z hz).value,he hL⟩

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
