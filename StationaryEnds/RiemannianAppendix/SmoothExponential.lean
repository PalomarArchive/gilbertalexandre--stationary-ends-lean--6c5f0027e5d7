module

public import StationaryEnds.RiemannianAppendix.CompleteSpray

/-!
# The complete smooth exponential in a tangent chart

The time-one endpoint is smooth in both initial coordinates. Uniqueness
identifies its restriction to the segment from zero to `v` with the full
solution starting at velocity `v`. Differentiating this identity, including
at the endpoints, gives the derivative at zero and the radial geodesic
equation. Quadratic homogeneity extends the equation to every real time.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g}

theorem Geodesic.rescale {q u : ℝ → E3} (h : C.Geodesic 0 1 q u)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    C.Geodesic 0 1 (fun t => q (a*t)) (fun t => a • u (a*t)) := by
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 ht.1, (mul_le_of_le_one_left ht.1 ha.2).trans ht.2⟩
  have hd (t : ℝ) : HasDerivAt (fun s => a*s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  constructor
  · exact fun t ht => (h.tangent _ (hm t ht)).scomp _ (hd t)
  · intro t ht
    have he := ((h.motion _ (hm t ht)).scomp _ (hd t)).const_smul a
    simpa only [Function.comp_apply, map_smul, smul_apply, smul_neg] using! he

theorem radial_deriv {F : E3 → E3} (hf : ContDiff ℝ ∞ F) (v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • v)) (fderiv ℝ F (t • v) v) t := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd

theorem radial_second {F : E3 → E3} (hf : ContDiff ℝ ∞ F) (v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (s • v) v)
      (fderiv ℝ (fderiv ℝ F) (t • v) v v) t := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have hs : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  have he := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd
  exact (ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp_hasDerivAt t he

private theorem same_deriv {q r : ℝ → E3} {a b : E3} {t : ℝ}
    (hq : HasDerivAt q a t) (hr : HasDerivAt r b t) (he : EqOn q r (Icc (0:ℝ) 1))
    (ht : t ∈ Icc (0:ℝ) 1) : a = b := by
  have hh : HasDerivWithinAt q b (Icc 0 1) t :=
    hr.hasDerivWithinAt.congr (fun _ hx => he hx) (he ht)
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  exact (hq.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)

/-- Radial comparison with a given geodesic segment. The identities at
zero and at one are genuine two-sided derivatives of the smooth endpoint. -/
theorem radial_compare {F : E3 → E3} (hf : ContDiff ℝ ∞ F)
    {q u : ℝ → E3} (hg : C.Geodesic 0 1 q u) {v : E3}
    (he : ∀ s ∈ Icc (0:ℝ) 1, F (s • v) = q s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    fderiv ℝ F (t • v) v = u t ∧
    fderiv ℝ (fderiv ℝ F) (t • v) v v =
      -(C.Γ (F (t • v)) (fderiv ℝ F (t • v) v) (fderiv ℝ F (t • v) v)) := by
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : fderiv ℝ F (s • v) v = u s :=
    same_deriv (radial_deriv hf v s) (hg.tangent _ hs) (fun r hr => he r hr) hs
  refine ⟨hv t ht, ?_⟩
  rw [he t ht, hv t ht]
  exact same_deriv (radial_second hf v t) (hg.motion _ ht) (fun r hr => hv r hr) ht

/-- A smooth endpoint map on the whole coordinate tangent bundle. -/
structure Endpoint (C : MetricConnection g) where
  point : E3 × E3 → E3
  smooth : ContDiff ℝ ∞ point
  segment : ∀ x v : E3, ∃ q u, C.Geodesic 0 1 q u ∧ q 0 = x ∧ u 0 = v ∧
    q 1 = point (x,v)

namespace Endpoint

variable (P : Endpoint C)

theorem radial {q u : ℝ → E3} {x v : E3} (h : C.Geodesic 0 1 q u)
    (hx : q 0 = x) (hv : u 0 = v) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    P.point (x,s • v) = q s := by
  obtain ⟨q', u', hh, hq, hu, hp⟩ := P.segment x (s • v)
  have e := hh.unique (h.rescale hs) (hq.trans (by rw [mul_zero, hx]))
    (hu.trans (by rw [mul_zero, hv]))
  rw [← hp]
  simpa using e.1 (right_mem_Icc.mpr zero_le_one)

def exp (x : E3) (B : E3 →L[ℝ] E3) (v : E3) := P.point (x, B v)

theorem smooth_exp (x : E3) (B : E3 →L[ℝ] E3) : ContDiff ℝ ∞ (P.exp x B) :=
  P.smooth.comp (contDiff_const.prodMk B.contDiff)

theorem segment_exp (x : E3) (B : E3 →L[ℝ] E3) (v : E3) :
    ∃ q u, C.Geodesic 0 1 q u ∧ q 0 = x ∧ u 0 = B v ∧
      ∀ t ∈ Icc (0:ℝ) 1, P.exp x B (t • v) = q t := by
  obtain ⟨q, u, h, hx, hv, _⟩ := P.segment x (B v)
  refine ⟨q, u, h, hx, hv, fun t ht => ?_⟩
  rw [exp, map_smul]
  exact P.radial h hx hv ht

theorem exp_zero (x : E3) (B : E3 →L[ℝ] E3) : P.exp x B 0 = x := by
  obtain ⟨q, u, _, hx, _, he⟩ := P.segment_exp x B 0
  simpa using (he 0 (left_mem_Icc.mpr zero_le_one)).trans hx

theorem derivative_exp (x : E3) (B : E3 →L[ℝ] E3) :
    fderiv ℝ (P.exp x B) 0 = B := by
  ext v : 1
  obtain ⟨q, u, hg, _, hv, he⟩ := P.segment_exp x B v
  have hd := (radial_compare (P.smooth_exp x B) hg he 0 (left_mem_Icc.mpr zero_le_one)).1
  simpa using hd.trans hv

theorem second_exp (x : E3) (B : E3 →L[ℝ] E3) (v : E3) (t : ℝ) :
    let F := P.exp x B
    fderiv ℝ (fderiv ℝ F) (t • v) v v =
      -(C.Γ (F (t • v)) (fderiv ℝ F (t • v) v) (fderiv ℝ F (t • v) v)) := by
  have hs (w : E3) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      let F := P.exp x B
      fderiv ℝ (fderiv ℝ F) (s • w) w w =
        -(C.Γ (F (s • w)) (fderiv ℝ F (s • w) w) (fderiv ℝ F (s • w) w)) := by
    obtain ⟨q, u, hg, _, _, he⟩ := P.segment_exp x B w
    exact (radial_compare (P.smooth_exp x B) hg he s hs).2
  by_cases ht : t = 0
  · exact hs v t (by rw [ht]; exact left_mem_Icc.mpr zero_le_one)
  have he := hs (t • v) 1 (right_mem_Icc.mpr zero_le_one)
  intro F
  apply smul_right_injective E3 ht
  apply smul_right_injective E3 ht
  simpa only [one_smul, map_smul, smul_apply, smul_neg, F] using he

theorem equation (x : E3) (B : E3 →L[ℝ] E3) (v : E3) (t : ℝ) :
    let F := P.exp x B
    HasDerivAt (fun s : ℝ => fderiv ℝ F (s • v) v)
      (-(C.Γ (F (t • v)) (fderiv ℝ F (t • v) v) (fderiv ℝ F (t • v) v))) t :=
  (radial_second (P.smooth_exp x B) v t).congr_deriv (P.second_exp x B v t)

end Endpoint

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

/-- Properness and the intrinsic length estimate give a smooth time-one
endpoint without any a priori geodesic flow or injectivity hypotheses. -/
theorem exists_endpoint (C : MetricConnection g) [ProperSpace X] (h : Physical μ Φ g) :
    Nonempty (Endpoint C) := by
  obtain ⟨Y, hy, hd, hs⟩ := C.smooth_spray h zero_le_one
  refine ⟨⟨fun z => (Y z 1).1, (hs 1 (right_mem_Icc.mpr zero_le_one)).fst, ?_⟩⟩
  intro x v
  exact ⟨_, _, C.geodesic_of_spray (hd (x,v)), congrArg Prod.fst (hy (x,v)),
    congrArg Prod.snd (hy (x,v)), rfl⟩

/-- The complete smooth exponential in any prescribed linear tangent
coordinates. Orthogonality of the initial frame is needed only for
normalization of lengths. -/
theorem exists_exp (C : MetricConnection g) [ProperSpace X] (h : Physical μ Φ g)
    (y : E3) (B : E3 →L[ℝ] E3) :
    ∃ F : E3 → E3, ContDiff ℝ ∞ F ∧ F 0 = y ∧ fderiv ℝ F 0 = B ∧
      ∀ (v : E3) (t : ℝ), HasDerivAt (fun s : ℝ => fderiv ℝ F (s • v) v)
        (-(C.Γ (F (t • v)) (fderiv ℝ F (t • v) v) (fderiv ℝ F (t • v) v))) t := by
  obtain ⟨P⟩ := C.exists_endpoint h
  exact ⟨P.exp y B, P.smooth_exp y B, P.exp_zero y B, P.derivative_exp y B, P.equation y B⟩

end StationaryEnds.RiemannianAppendix.MetricConnection
