module

public import StationaryEnds.Completeness.ParallelTransport
public import StationaryEnds.RiemannianAppendix.MinimizingReach

/-!
# A smooth family of endpoint variations

Use a parallel orthonormal frame along the minimizing geodesic with
constant speed on the unit interval. This also treats the constant
geodesic. A displacement at the second endpoint is transported
backwards and multiplied by the affine parameter.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {g : E3 → Bil3} {C : MetricConnection g}

structure ComparisonArc (C : MetricConnection g) where
  q : ℝ → E3
  u : ℝ → E3
  W : ℝ → Frame
  smooth_q : ContDiff ℝ ∞ q
  smooth_u : ContDiff ℝ ∞ u
  geodesic : C.Geodesic 0 1 q u
  parallel : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt W (-((C.Γ (q t) (u t)).comp (W t))) t
  ortho : ∀ t ∈ Icc (0:ℝ) 1, OrthonormalAt (g (q t)) (W t)

namespace ComparisonArc

variable (A : ComparisonArc C)

lemma smooth_frame : ContDiffOn ℝ ∞ A.W (Icc 0 1) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun t ht => (A.parallel t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd := uniqueDiffOn_Icc (zero_lt_one' ℝ)
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hd]
    refine ⟨fun t ht => (A.parallel t ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    have hc : ContDiff ℝ n (fun t => C.Γ (A.q t) (A.u t)) :=
      ((C.smoothΓ.comp A.smooth_q).clm_apply A.smooth_u).of_le (by simp)
    refine (hc.contDiffOn.clm_comp ih).neg.congr ?_
    intro t ht
    exact (A.parallel t ht).hasDerivWithinAt.derivWithin (hd t ht)

lemma invertible : (A.W 1).IsInvertible := by
  have he : Function.Surjective (A.W 1).toLinearMap :=
    frame_onto (A.ortho _ (right_mem_Icc.mpr zero_le_one))
  exact ⟨ContinuousLinearEquiv.ofBijective (A.W 1)
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr he))
    (LinearMap.range_eq_top.mpr he),rfl⟩

def field (v : E3) (t : ℝ) := t • A.W t v

def velocity (v : E3) (t : ℝ) :=
  A.W t v - C.Γ (A.q t) (A.u t) (A.field v t)

lemma field_admissible (v : E3) : IndexForm.Admissible 0 1 (A.field v) (A.velocity v) := by
  have hc := A.smooth_frame.continuousOn.clm_apply (continuousOn_const (c := v))
  constructor
  · intro t ht
    have hd := (A.parallel t ht).clm_apply (hasDerivAt_const t v)
    refine ((hasDerivAt_id' t).smul hd).congr_deriv ?_
    simp [field,velocity,sub_eq_add_neg,add_comm]
  have hg := (C.smoothΓ.continuous.comp A.smooth_q.continuous).clm_apply A.smooth_u.continuous
  exact hc.sub (hg.continuousOn.clm_apply (continuousOn_id.smul hc))

def trial (y : E3) (t : ℝ) :=
  A.q t + A.field ((A.W 1).inverse (y - A.q 1)) t

def tangent (y : E3) (t : ℝ) :=
  A.u t + A.velocity ((A.W 1).inverse (y - A.q 1)) t

lemma admissible (y : E3) : IndexForm.Admissible 0 1 (A.trial y) (A.tangent y) := by
  have hq := A.geodesic.admissible
  have hv := A.field_admissible ((A.W 1).inverse (y - A.q 1))
  exact ⟨fun t ht => (hq.1 t ht).fun_add (hv.1 t ht),hq.2.add hv.2⟩

lemma initial (y : E3) : A.trial y 0 = A.q 0 := by simp [trial,field]

lemma terminal (y : E3) : A.trial y 1 = y := by
  simp [trial,field,A.invertible.self_apply_inverse]

lemma variation_line (d : E3) (r t : ℝ) :
    A.trial (A.q 1 + r • d) t = A.q t + r • A.field ((A.W 1).inverse d) t ∧
    A.tangent (A.q 1 + r • d) t = A.u t + r • A.velocity ((A.W 1).inverse d) t := by
  simp only [trial,tangent,velocity,field,add_sub_cancel_left,map_smul,smul_sub]
  simp [smul_comm t r]

lemma smooth_trial : ContDiffOn ℝ ∞ (Function.uncurry A.trial)
    (univ ×ˢ Icc (0:ℝ) 1) := by
  let S := (univ : Set E3) ×ˢ Icc (0:ℝ) 1
  have hw : ContDiffOn ℝ ∞ (fun p => A.W p.2) S :=
    A.smooth_frame.comp contDiffOn_snd (fun _ h => h.2)
  have hv : ContDiff ℝ ∞ (fun p : E3 × ℝ => (A.W 1).inverse (p.1 - A.q 1)) :=
    (A.W 1).inverse.contDiff.comp (contDiff_fst.sub contDiff_const)
  exact (A.smooth_q.comp contDiff_snd).contDiffOn.add
    (contDiffOn_snd.smul (hw.clm_apply hv.contDiffOn))

lemma smooth_tangent : ContDiffOn ℝ ∞ (Function.uncurry A.tangent)
    (univ ×ˢ Icc (0:ℝ) 1) := by
  let S := (univ : Set E3) ×ˢ Icc (0:ℝ) 1
  have hw : ContDiffOn ℝ ∞ (fun p => A.W p.2) S :=
    A.smooth_frame.comp contDiffOn_snd (fun _ h => h.2)
  have hv : ContDiff ℝ ∞ (fun p : E3 × ℝ => (A.W 1).inverse (p.1 - A.q 1)) :=
    (A.W 1).inverse.contDiff.comp (contDiff_fst.sub contDiff_const)
  have hu := A.smooth_u.comp (contDiff_snd (E := E3))
  have hq := A.smooth_q.comp (contDiff_snd (E := E3))
  have hf := hw.clm_apply hv.contDiffOn
  exact hu.contDiffOn.add (hf.sub (((C.smoothΓ.comp hq).clm_apply hu).contDiffOn.clm_apply
    (contDiffOn_snd.smul hf)))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}

theorem exists_minimizer [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (x y : E3) :
    ∃ A : ComparisonArc C, A.q 0 = x ∧ A.q 1 = y ∧
      (∀ t, g (A.q t) (A.u t) (A.u t) = dist (Φ y) (Φ x)^2) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (Φ (A.q t)) (Φ x) ≤ dist (Φ y) (Φ x) := by
  obtain ⟨P⟩ := Exponential.nonempty h C (Φ x)
  obtain ⟨v,hv,hn⟩ := P.reaches h ha (Φ y)
  obtain ⟨B,hB⟩ := C.exists_orthonormal (P.ray v 0)
  have hu := P.geodesic v 0 1
  obtain ⟨W,_,hw,ho⟩ := transport_exists hu zero_le_one hB
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
  let A : ComparisonArc C :=
    ⟨P.ray v,P.vel v,W,P.smooth.comp hs,
      ((P.smooth.fderiv_right (m := ∞) (by simp)).comp hs).clm_apply contDiff_const,hu,hw,ho⟩
  refine ⟨A,?_,?_,fun t => (P.speed v t).trans (congrArg (·^2) hn.symm),?_⟩
  · change P.F ((0:ℝ) • v) = x
    rw [zero_smul]
    exact Φ.injective P.base
  · change P.F ((1:ℝ) • v) = y
    rw [one_smul]
    exact Φ.injective hv
  intro t ht
  have hh := P.length h (t • v) 0 zero_le_one
  simp only [zero_smul,P.base,sub_zero,one_mul,norm_smul,Real.norm_of_nonneg ht.1] at hh
  exact hh.trans ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_eq hn.symm)

end ComparisonArc

end StationaryEnds.Completeness
