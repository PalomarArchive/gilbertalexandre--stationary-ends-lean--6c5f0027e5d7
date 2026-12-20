module

public import StationaryEnds.Completeness.LocalStationary

/-!
# Conformal lengths along interior metric segments

The rescaled coefficients obey the same overlap law. In the time
parameter of a unit geodesic, their length density is the exponential
weight. The upper estimate for arbitrary chartwise intrinsic distance
follows by finite subdivision, without requiring a global coordinate
description of the segment.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

variable {D : Core A} {L : X → ℝ} {p : ℝ} {γ : ℝ → Point G D}

lemma SmoothScalar.continuousAt (h : SmoothScalar A L) (hx : x ∉ A.boundary) :
    ContinuousAt L x := by
  obtain ⟨i,hi⟩ := A.cover x hx
  have hc := (h i _ ((A.patch i).map_target hi)).continuousAt
  refine (hc.comp ((A.patch i).continuousAt_symm hi)).congr ?_
  filter_upwards [(A.patch i).open_target.mem_nhds hi] with y hy
  exact congrArg L ((A.patch i).right_inv hy)

set_option synthInstance.maxHeartbeats 400000 in
def scale (G : Riemannian A) (h : SmoothScalar A L) (p : ℝ) : Riemannian A where
  form i := conformal (G.form i) (L ∘ A.patch i) p
  smooth i y hy := by
    have hs : ContDiff ℝ ∞ (fun z : ℝ × Bil3 => z.1 • z.2) := by
      refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
      exact contDiff_fst.mul ((contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)
    have he : ContDiffAt ℝ ∞ (fun z => exp (-p * (L ∘ A.patch i) z) ^ 2) y :=
      ((contDiffAt_const.mul (h _ _ hy)).exp).pow 2
    exact hs.contDiffAt.comp y (he.prodMk (G.smooth _ _ hy))
  symm i y hy u w := by simp only [conformal,smul_apply,G.symm _ _ hy u w]
  pos i y hy u hu := mul_pos (sq_pos_of_pos (exp_pos _)) (G.pos i _ hy _ hu)
  change i j y hy u w := by
    have hm : A.patch j (A.change i j y) = A.patch i y := (Atlas.change_near hy).self_of_nhds
    simp only [conformal,smul_apply,Function.comp_apply,hm,G.change _ _ _ hy]

lemma scaled_speed (G : Riemannian A) (h : SmoothScalar A L) (p : ℝ) (i : I)
    (q u : ℝ → E3) (t : ℝ) :
    speed ((scale G h p).form i) q u t =
      exp (-p * L (A.patch i (q t))) * speed (G.form i) q u t :=
  conformal_speed _ _ _ _ _ _

lemma regular_weight (h : SmoothScalar A L) (p : ℝ) {f : ℝ → X}
    (hc : ContinuousOn f (Icc a b)) (hn : MapsTo f (Icc a b) A.boundaryᶜ) :
    ContinuousOn (weight p (L ∘ f)) (Icc a b) := by
  have hl : ContinuousOn (L ∘ f) (Icc a b) :=
    fun t ht => (h.continuousAt (hn ht)).comp_continuousWithinAt (hc t ht)
  exact continuous_exp.comp_continuousOn (continuousOn_const.mul hl)

variable [T2Space X] [PreconnectedSpace X]

lemma UnitArc.local_model (h : UnitArc γ (Icc a b)) (hab : a < b) (ht : t ∈ Icc a b)
    (hn : γ t ≠ base G D) :
    ∃ (i : I) (q u : ℝ → E3), ContDiff ℝ ∞ q ∧ (∀ r, HasDerivAt q (u r) r) ∧
      Continuous u ∧ ∀ᶠ s in 𝓝[Icc a b] t, q s ∈ (A.patch i).source ∧
        A.patch i (q s) = (γ s).val ∧ G.form i (q s) (u s) (u s) = 1 := by
  obtain ⟨i,hi⟩ := A.cover _ (D.outside ((outside_iff _).mpr hn))
  obtain ⟨g,C,hc,he⟩ := G.model ((A.patch i).map_target hi)
  obtain ⟨q,u,hq,hq'⟩ := h.local_line hab ht hn hi C hc he
  have hh := hq'.self_of_nhdsWithin ht
  have hv : (A.patch i).symm (γ t).val = q t := by
    rw [← hh.2,(A.patch i).left_inv hh.1]
  rw [hv] at he
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun s => (hq.motion s).continuousAt
  refine ⟨i,q,u,hq.smooth,hq.tangent,hu,?_⟩
  filter_upwards [hq',mem_nhdsWithin_of_mem_nhds
    (hq.smooth.continuous.continuousAt.eventually he)] with s hs hs'
  exact ⟨hs.1,hs.2,by rw [← hs']; exact hq.unit _⟩

lemma UnitArc.scaled (h : UnitArc γ (Icc a b)) (hab : a ≤ b)
    (hn : ∀ t ∈ Icc a b, γ t ≠ base G D) (hl : SmoothScalar A L) (p : ℝ) :
    intrinsic (scale G hl p) (γ a).val (γ b).val ≤
      ENNReal.ofReal (∫ t in a..b, weight p (fun r => L (γ r).val) t) := by
  let f := weight p (fun r => L (γ r).val)
  have hc : ContinuousOn f (Icc a b) :=
    regular_weight hl p (f := fun r => (γ r).val)
      (fun _ ht => (continuous_val (hn _ ht)).comp_continuousWithinAt (h.continuous _ ht))
      (fun _ ht => D.outside ((outside_iff _).mpr (hn _ ht)))
  have hf (s t : ℝ) (hst : s ≤ t) : 0 ≤ ∫ r in s..t, f r :=
    intervalIntegral.integral_nonneg hst (fun _ _ => (exp_pos _).le)
  have hr : ∀ t, intrinsic (scale G hl p) (γ t).val (γ t).val ≤
      ENNReal.ofReal (∫ r in t..t, f r) := by
    intro t
    rw [intervalIntegral.integral_same]
    exact Full.intrinsic_le (.stay _)
  rcases hab.eq_or_lt with rfl|hab
  · exact hr _
  refine on_segment (P := fun s t => intrinsic (scale G hl p) (γ s).val (γ t).val ≤
    ENNReal.ofReal (∫ r in s..t, f r)) hab.le (hr a) ?_ ?_
  · intro s t hs hst ht h₁ h₂
    have hj : IntervalIntegrable f volume a s := (hc.mono (Icc_subset_Icc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs
    have hk : IntervalIntegrable f volume s t := (hc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
    rw [← intervalIntegral.integral_add_adjacent_intervals hj hk,ENNReal.ofReal_add (hf _ _ hs) (hf _ _ hst)]
    exact (intrinsic_triangle _ _ _ _).trans (add_le_add h₁ h₂)
  intro r hrt
  obtain ⟨i,q,u,_,hd,hu,he⟩ := h.local_model hab hrt (hn _ hrt)
  refine ⟨_,he,?_⟩
  intro s t _ hst _ hs
  have ha : Arc A i s t q u := ⟨hst,⟨fun t _ => hd t,hu.continuousOn⟩,fun _ hx => (hs hx).1⟩
  have he' : (scale G hl p).length i s t q u = ∫ r in s..t, f r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro x hx
    rw [scaled_speed,speed,(hs hx).2.2,Real.sqrt_one,mul_one,(hs hx).2.1]
    rfl
  have h' := Full.intrinsic_le (Route.chart (G := scale G hl p) (K := ∅) ha)
  rwa [(hs (left_mem_Icc.mpr hst)).2.1,(hs (right_mem_Icc.mpr hst)).2.1,he'] at h'

end StationaryEnds.Completeness.Full
