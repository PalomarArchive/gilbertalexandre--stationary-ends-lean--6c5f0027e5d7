module

public import StationaryEnds.PhysicalEnd
public import StationaryEnds.EikonalDistance

/-!
# Intrinsic radius under coordinate changes

Mapping each C¹ arc by a local isometry preserves its length. A pair of
nested chart balls then transports the distance germ even when the
coordinate transformation does not map coordinate balls to balls.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

section Arcs

variable {g h : Point → Eikonal.Mat} {K L : Set Point}
  {x y : Point} {F G : Point → Point} {l : ℝ}

/-- Push a C¹ arc forward in arbitrary local coordinates. -/
def pushSegment (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) (hm : MapsTo F K L)
    (p : Segment K x y) : Segment L (F x) (F y) where
  a := p.a
  b := p.b
  ab := p.ab
  γ := F ∘ p.γ
  v t := fderiv ℝ F (p.γ t) (p.v t)
  start := congrArg F p.start
  finish := congrArg F p.finish
  maps := hm.comp p.maps
  deriv t ht := ((hf _ (p.maps ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt
    t (p.deriv t ht)
  cont t ht := (((hf _ (p.maps ht)).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
    (p.continuous t ht)).clm_apply (p.cont t ht)

theorem push_length (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) (hm : MapsTo F K L)
    (he : ∀ z ∈ K, pullMetric F h z = g z) (p : Segment K x y) :
    (pushSegment hf hm p).length h = p.length g := by
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (pushSegment hf hm p).ab]
  intro t ht
  change speed h (F (p.γ t)) (fderiv ℝ F (p.γ t) (p.v t)) = speed g (p.γ t) (p.v t)
  have hd := (hf _ (p.maps ht)).differentiableAt one_ne_zero
  rw [speed, speed, ← he _ (p.maps ht), pullMetric, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (p.v t), Matrix.vecMul_transpose,
    jac_action hd]

theorem push_reach (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) (hm : MapsTo F K L)
    (he : ∀ z ∈ K, pullMetric F h z = g z) (p : Reach g K x y l) :
    Reach h L (F x) (F y) l := by
  induction p with
  | nil hx => exact Reach.nil (hm hx)
  | cons p _ ih =>
    rw [← push_length hf hm he p]
    exact Reach.cons (pushSegment hf hm p) ih

theorem distances_bound (hK : Convex ℝ K) (h₀ : (0 : Point) ∈ K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) (hm : MapsTo F K L)
    (he : ∀ z ∈ K, pullMetric F h z = g z) (hz : F 0 = 0) (hx : x ∈ K) :
    distance h L (F x) ≤ distance g K x := by
  refine le_csInf ⟨_, Reach.single (Segment.chord hK hx h₀)⟩ ?_
  intro s hs
  have hp := push_reach hf hm he (show Reach g K x 0 s from hs)
  rw [hz] at hp
  exact distance_le hp

theorem distance_nonnegative (g : Point → Eikonal.Mat)
    {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.closedBall (0 : Point) r) :
    0 ≤ distance g (Metric.closedBall 0 r) x :=
  le_csInf ⟨_, Reach.single (Segment.chord (convex_closedBall _ _)
    hx (Metric.mem_closedBall_self hr.le))⟩ (fun _ hs => Reach.nonneg hs)

end Arcs

section Distance

variable {g h : Point → Eikonal.Mat} {u : Point → ℝ} {F G : Point → Point}

/-- A distance germ is unchanged by a C¹ change of coordinates that fixes
the vertex and pulls the metric back. The length sets in individual
coordinate balls need not agree. -/
theorem pull_distance (hf : ContDiffAt ℝ 1 F 0) (hg : ContDiffAt ℝ 1 G 0)
    (hz : F 0 = 0) (hw : G 0 = 0) (hl : G ∘ F =ᶠ[𝓝 0] id)
    (he : pullMetric F h =ᶠ[𝓝 0] g) (hd : pullMetric G g =ᶠ[𝓝 0] h)
    (hs : SquaredDistance h u) : SquaredDistance g (u ∘ F) := by
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [hz] using hf.continuousAt.tendsto
  have hu : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [hw] using hg.continuousAt.tendsto
  obtain ⟨R, hR, hbig⟩ := (eventually_mem_nhdsWithin.and hs).exists
  change 0 < R at hR
  have hrange := ht.eventually (Metric.closedBall_mem_nhds (0 : Point) hR)
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_closed_ball ((hf.eventually (by simp)).and (he.and hrange))] with r hr H
  change 0 < r at hr
  have hrr := Metric.closedBall_mem_nhds (0 : Point) hr
  obtain ⟨s, ⟨hp, hsmall⟩, H'⟩ :=
    ((eventually_mem_nhdsWithin.and hs).and
      (eventually_closed_ball ((hg.eventually (by simp)).and (hd.and (hu.eventually hrr))))).exists
  change 0 < s at hp
  filter_upwards [ht.eventually hbig, ht.eventually hsmall, hl, hrr,
    ht.eventually (Metric.closedBall_mem_nhds (0 : Point) hp)] with x ha hb hc hx hy
  have hu₁ := distances_bound (g := g) (h := h) (F := F)
    (L := Metric.closedBall 0 R) (convex_closedBall _ _) (Metric.mem_closedBall_self hr.le)
    (fun z h => (H z h).1) (fun _ h => (H _ h).2.2) (fun z h => (H z h).2.1) hz hx
  have hu₂ := distances_bound (g := h) (h := g) (F := G)
    (L := Metric.closedBall 0 r) (convex_closedBall _ _) (Metric.mem_closedBall_self hp.le)
    (fun z h => (H' z h).1) (fun _ h => (H' _ h).2.2) (fun z h => (H' z h).2.1) hw hy
  change G (F x) = x at hc
  rw [hc] at hu₂
  exact le_antisymm (ha.le.trans (pow_le_pow_left₀ (distance_nonnegative h hR (H x hx).2.2) hu₁ 2))
    ((pow_le_pow_left₀ (distance_nonnegative g hr hx) hu₂ 2).trans hb.ge)

end Distance

section Radius

variable {g : Point → Eikonal.Mat} {Ω κ : Point → ℝ} {O P : Eikonal.Mat} {v : Point}

theorem orient_pull_inverse (ho : O * P = 1) (g : Point → Eikonal.Mat) :
    pullMetric (orientSpace P) (pullMetric (orientSpace O) g) = g := by
  funext x
  simp only [pullMetric, orient_jac, orientSpace, mulVec_mulVec, ho, one_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ho,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, ho, Matrix.mul_one]

theorem orient_scalar_inverse (ho : O * P = 1) (u : Point → ℝ) :
    u ∘ orientSpace O ∘ orientSpace P = u := by
  funext x
  simp only [Function.comp_apply, orientSpace, mulVec_mulVec, ho, one_mulVec]

theorem pull_radius (ho : O * P = 1) (h : Radius g Ω v κ) :
    Radius (pullMetric (orientSpace O) g) (Ω ∘ orientSpace O) (Oᵀ *ᵥ v)
      (κ ∘ orientSpace O) := by
  refine ⟨orient_analytic h.1 O, by simp [orient_zero, h.2.1], ?_, ?_⟩
  · intro y
    have hd : DifferentiableAt ℝ κ (orientSpace O 0) := by rw [orient_zero]; exact h.1.differentiableAt
    rw [fderiv_comp _ hd (orient_smooth _ _).differentiableAt, ContinuousLinearMap.comp_apply,
      orient_zero, ← jac_action (orient_smooth _ _).differentiableAt, orient_jac, h.2.2.1]
    exact (Matrix.dotProduct_mulVec v O y).trans
      (congrArg (fun x : Point => x ⬝ᵥ y) (Matrix.mulVec_transpose O v).symm)
  · have he : confMetric (scale (κ ∘ orientSpace O)) (pullMetric (orientSpace O) g) =
        pullMetric (orientSpace O) (confMetric (scale κ) g) := by
      funext x
      simp only [confMetric, scale, pullMetric, Function.comp_apply, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [he]
    exact pull_distance (F := orientSpace O) (G := orientSpace P)
      (orient_smooth _ _).contDiffAt (orient_smooth _ _).contDiffAt (orient_zero _) (orient_zero _)
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, orientSpace, mulVec_mulVec, mul_eq_one_comm.mp ho,
          one_mulVec, id_eq]) EventuallyEq.rfl (EventuallyEq.of_eq (orient_pull_inverse ho _)) h.2.2.2

theorem radius_in_frame (ho : O * P = 1) :
    Radius g Ω v κ ↔ Radius (pullMetric (orientSpace O) g) (Ω ∘ orientSpace O)
      (Oᵀ *ᵥ v) (κ ∘ orientSpace O) := by
  refine ⟨pull_radius ho, fun h => ?_⟩
  have h' := pull_radius (mul_eq_one_comm.mp ho) h
  rw [orient_pull_inverse ho, Function.comp_assoc, Function.comp_assoc,
    orient_scalar_inverse ho, orient_scalar_inverse ho, mulVec_mulVec,
    ← Matrix.transpose_mul, ho, Matrix.transpose_one, one_mulVec] at h'
  exact h'

end Radius

section Orbit

open Unrestricted

variable {g : Point → Eikonal.Mat} {Ω M J : Point → ℝ}

/-- Transport of the orbit Ricci equation by the given frame, with
the literal inverse and the physical metric in the initial coordinates. -/
theorem ChartAt.orbit (C : ChartAt Ω g) (e : Frame (g 0))
    (hm : AnalyticAt ℝ M 0) (hj : AnalyticAt ℝ J 0)
    (hr : ∀ᶠ x in puncture, ∀ i j,
      ricci (confMetric (factor Ω) g) (inverse (confMetric (factor Ω) g)) i j x =
        stressT minkowski21L (potentials Ω M J) i j x) :
    Completion (Ω ∘ orientSpace e.basis) (M ∘ orientSpace e.basis)
      (J ∘ orientSpace e.basis) (pullMetric (orientSpace e.basis) g) := by
  let F := orientSpace e.basis
  let γ := confMetric (factor Ω) g
  let γ' := confMetric (factor (Ω ∘ F)) (pullMetric F g)
  let γi' := confInv (factor (Ω ∘ F)) (inverse (pullMetric F g))
  have hγ : pullMetric F γ = γ' := by
    funext x
    simp only [γ, γ', confMetric, pullMetric, factor, Function.comp_apply,
      Matrix.mul_smul, Matrix.smul_mul]
  have hd : ∀ᶠ x in puncture, DifferentiableAt ℝ (potentials Ω M J) x := by
    filter_upwards [C.pos, C.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hm.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hj.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hp ho ha hb
    exact (potentials_smooth (k := 1) ho ha hb hp).differentiableAt one_ne_zero
  refine ⟨C.framed e, orient_analytic hm _, orient_analytic hj _, ?_⟩
  filter_upwards [e.tends.eventually C.physical, e.tends.eventually hr, e.tends.eventually hd,
    (C.framed e).physical_c3] with x hg hs hc hg'
  have hi : ∀ᶠ y in 𝓝 x, γi' y * pullMetric F γ y = 1 := by
    rw [hγ]
    exact hg'.inv.mono fun _ h => mul_eq_one_comm.mp h
  intro i j
  change ricci γ' γi' i j x = stressT minkowski21L (fun y => potentials Ω M J (orientSpace e.basis y)) i j x
  have hp : MetricC3 γ (inverse γ) (F x) := metricC3_literal hg
  rw [← hγ, ricci_pull hp (orient_smooth _ _).contDiffAt hg'.metricNear.diffInv hi,
    stressT_pull _ hc (orient_smooth _ _).differentiableAt]
  simp only [γ, F, hs]

theorem radius_from_frame (e : Frame (g 0))
    (D : Completion (Ω ∘ orientSpace e.basis) M J (pullMetric (orientSpace e.basis) g))
    (v : Point) :
    ∃ κ, Radius g Ω v κ ∧ ∀ w, Radius g Ω v w → w =ᶠ[𝓝 0] κ := by
  obtain ⟨κ, hκ, hu⟩ := D.radius (e.basisᵀ *ᵥ v)
  have ho := Matrix.mul_nonsing_inv _ e.unit
  have hi := Matrix.nonsing_inv_mul _ e.unit
  refine ⟨κ ∘ orientSpace e.basis⁻¹, (radius_in_frame ho).mpr ?_, fun w hw => ?_⟩
  · rw [Function.comp_assoc, orient_scalar_inverse hi]
    exact hκ
  · have he := hu _ ((radius_in_frame ho).mp hw)
    filter_upwards [(orient_tends e.basis⁻¹).eventually he] with x hx
    rw [Function.comp_apply, e.right] at hx
    exact hx

/-- Lemma 6 for the orbit Ricci equation in the original completion
coordinates, with no prescribed normalization of the matrix at the vertex. -/
theorem ChartAt.radius (C : ChartAt Ω g)
    (hm : AnalyticAt ℝ M 0) (hj : AnalyticAt ℝ J 0)
    (hr : ∀ᶠ x in puncture, ∀ i j,
      ricci (confMetric (factor Ω) g) (inverse (confMetric (factor Ω) g)) i j x =
        stressT minkowski21L (potentials Ω M J) i j x) (v : Point) :
    ∃ κ, Radius g Ω v κ ∧ ∀ w, Radius g Ω v w → w =ᶠ[𝓝 0] κ :=
  radius_from_frame (Frame.ofPositive C.positive) (C.orbit _ hm hj hr) v

/-- The radius exists uniquely for every covector of the physical end,
directly from its four-dimensional vacuum equation. -/
theorem PhysicalEnd.radius (A : PhysicalEnd) (v : Point) :
    ∃ κ, Radius A.h A.Ω v κ ∧ ∀ w, Radius A.h A.Ω v w → w =ᶠ[𝓝 0] κ :=
  let e := Frame.ofPositive A.chart.positive
  radius_from_frame e (A.framed e).full.toCompletion v

end Orbit

section Energy

variable {g H K : Point → Eikonal.Mat} {Ω κ u : Point → ℝ} {F : Point → Point}
  {x v : Point}

theorem pull_energy (hf : DifferentiableAt ℝ F x) (hu : DifferentiableAt ℝ u (F x))
    (hg : MetricNear g H (F x)) (hi : K x * pullMetric F g x = 1) :
    energy (u ∘ F) K x = energy u H (F x) := by
  have hd : covector (u ∘ F) x = (jacMat F x)ᵀ *ᵥ covector u (F x) := by
    ext i
    exact pd_comp hu hf i
  rw [energy_dot, energy_dot]
  unfold Eikonal.gradient
  rw [hd, dotProduct_comm,
    Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    jacMat_mul_inv_transpose hg hi]

theorem eikonal_energy (g : Point → Eikonal.Mat)
    (hd : DifferentiableAt ℝ (defining Ω κ) x) :
    EikonalAt Ω (inverse g) κ x ↔
      Real.exp (-(2 * κ x)) * energy (defining Ω κ) (inverse g) x = 4 * defining Ω κ x := by
  simp only [EikonalAt, energy, defining, Finset.mul_sum, mul_assoc,
    pdiff_eq_pd_of_differentiableAt (show DifferentiableAt ℝ (fun y => Real.exp (κ y) * Ω y) x
      from hd)]
  rfl

theorem ChartAt.eikonal (c : ChartAt Ω g) (h : Radius g Ω v κ) :
    ∀ᶠ x in 𝓝 0, EikonalAt Ω (inverse g) κ x := by
  let e := Frame.ofPositive c.positive
  have h₁ := pull_radius (Matrix.mul_nonsing_inv _ e.unit) h
  have d := c.framed e
  have he := (squared_distance_iff_eikonal d.base d.metric d.inv_an
    (d.c3.inv.and d.symm) d.an d.value d.grad d.pos h₁.1 h₁.2.1).mp h₁.2.2.2
  have ha : AnalyticAt ℝ (defining Ω κ) 0 := h.1.rexp.mul c.an
  have ht : ∀ᶠ x in 𝓝 0, EikonalAt Ω (inverse g) κ (orientSpace e.basis x) := by
    filter_upwards [he, d.c3.eventually, (orient_tends e.basis).eventually
      (ha.eventually_analyticAt.and c.smooth.eventually)] with x hx hd hq
    have hf := (orient_smooth e.basis x).differentiableAt
    have hu := hq.1.differentiableAt
    rw [eikonal_energy _ hu]
    have hi := pull_energy hf hu hq.2.metricNear hd.metricNear.inv_mul
    rw [← hi]
    exact (eikonal_energy (pullMetric (orientSpace e.basis) g)
      (Ω := Ω ∘ orientSpace e.basis) (κ := κ ∘ orientSpace e.basis)
      (hu.comp _ hf)).mp hx
  filter_upwards [(orient_tends e.basis⁻¹).eventually ht] with x hx
  rwa [e.right] at hx

theorem ChartAt.orbit_lift (c : ChartAt Ω g) {M J : Point → ℝ}
    (hr : ∀ᶠ x in puncture, ∀ i j,
      ricci (confMetric (factor Ω) g) (confInv (factor Ω) (inverse g)) i j x =
        stressT minkowski21L (potentials Ω M J) i j x) :
    ∀ᶠ x in puncture, ∀ i j,
      ricci (confMetric (factor Ω) g) (inverse (confMetric (factor Ω) g)) i j x =
        stressT minkowski21L (potentials Ω M J) i j x := by
  filter_upwards [hr, c.physical] with x hq hg
  have hi : inverse (confMetric (factor Ω) g) =ᶠ[𝓝 x] confInv (factor Ω) (inverse g) :=
    hg.inv.mono fun _ h => inv_eq_right_inv h
  intro i j
  rw [ricci_congr (EventuallyEq.refl _ _) hi]
  exact hq i j

end Energy

end

end StationaryEnds.Punctured
