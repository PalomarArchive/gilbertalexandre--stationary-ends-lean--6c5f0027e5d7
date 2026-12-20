module

public import StationaryEnds.Completeness.ClusterLimit

/-!
# Continuing a bounded phase trajectory

A smooth globally Lipschitz truncation agrees with the spray on a
slightly larger closed ball. Integrating backwards from a positive
time gives the same trajectory by uniqueness. At the missing endpoint
the trajectory still lies in the original ball by continuity, so in a
two-sided neighborhood it satisfies the unmodified equation.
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

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

open Evolutions

lemma continue_state {f : Spacetime.State → Spacetime.State} (hf : ContDiff ℝ ∞ f)
    {z : ℝ → Spacetime.State} {R : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt z (f (z t)) t ∧ ‖z t‖ ≤ R) :
    ∃ Z : ℝ → Spacetime.State, Z =ᶠ[𝓝[>] (0:ℝ)] z ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt Z (f (Z t)) t := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < a at ha
  obtain ⟨F,hF,⟨K,hK⟩,hF'⟩ := smooth_truncation hf.neg (R+1)
  obtain ⟨Y,hY,h₀,hd,_⟩ := smooth_solution (show 0 ≤ a+1 by linarith) hF hK
  let Z := fun t => Y (z a) (a-t)
  have hc : Continuous Z := (hY _).comp (continuous_const.sub continuous_id)
  have hh : Z =ᶠ[𝓝[>] (0:ℝ)] z := by
    filter_upwards [Ioc_mem_nhdsGT ha] with t ht
    have ht' (s : ℝ) (hs : s ∈ Icc 0 (a-t)) : a-s ∈ Ioc 0 a := by
      constructor
      · linarith [ht.1,hs.2]
      linarith [hs.1]
    have heq : EqOn (Y (z a)) (fun s => z (a-s)) (Icc 0 (a-t)) := by
      refine solution_unique hF (fun s hs => hd _ _ ⟨hs.1,by linarith [ht.1,hs.2]⟩) ?_
        (by simp [h₀])
      intro s hs
      have h₁ : HasDerivAt z (f (z (a-s))) (a-s) ∧ ‖z (a-s)‖ ≤ R := he (ht' _ hs)
      have h₂ : z (a-s) ∈ closedBall (0:Spacetime.State) (R+1) := by
        rw [mem_closedBall,dist_zero_right]
        linarith [h₁.2]
      rw [hF' h₂]
      exact reversed h₁.1
    simpa only [Z,sub_sub_cancel] using heq (right_mem_Icc.mpr (sub_nonneg.mpr ht.2))
  have hr : ‖Z 0‖ ≤ R := by
    apply le_of_tendsto (hc.norm.continuousAt.continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0))
    filter_upwards [hh,h] with t ht h'
    rw [ht]
    exact h'.2
  refine ⟨Z,hh,?_⟩
  have hz : Z 0 ∈ ball (0:Spacetime.State) (R+1) := by
    rw [mem_ball,dist_zero_right]
    linarith
  filter_upwards [hc.continuousAt (isOpen_ball.mem_nhds hz),
    Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) ha] with t ht hu
  have hr' := reversed (t := t) (a := a) (hd (z a) (a-t)
    ⟨sub_nonneg.mpr hu.2.le,by linarith [hu.1]⟩)
  change HasDerivAt Z (-F (Z t)) t at hr'
  rw [hF' (ball_subset_closedBall ht),neg_neg] at hr'
  exact hr'

lemma states_bounded {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt r (deriv r t) t ∧ ‖deriv r t‖ ≤ R) :
    ∃ L : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ‖state r t‖ ≤ L := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  refine ⟨max (‖r a‖ + R*a) R,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  have hh (s : ℝ) (hs : s ∈ Icc t a) : HasDerivAt r (deriv r s) s ∧ ‖deriv r s‖ ≤ R :=
    he ⟨ht.1.trans_le hs.1,hs.2⟩
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun _ hs => (hh _ hs).1.hasDerivWithinAt)
    (C := R) (fun _ hs => (hh _ (Ico_subset_Icc_self hs)).2) a (right_mem_Icc.mpr ht.2)
  rw [state,Prod.norm_def]
  refine max_le_max ?_ (hh _ (left_mem_Icc.mpr ht.2)).2
  have hw := norm_sub_norm_le (r t) (r a)
  rw [norm_sub_rev] at hw
  linarith [mul_nonneg hR ht.1.le]

lemma continue_affine (M : Model S x) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), AffineAt M.metric r (deriv r) t ∧ ‖deriv r t‖ ≤ R) :
    ∃ r' : ℝ → Event, r' =ᶠ[𝓝[>] (0:ℝ)] r ∧ Solves M.metric r' 0 := by
  obtain ⟨L,hL⟩ := states_bounded hR (r := r) (h.mono (fun _ h' => ⟨h'.1.tangent,h'.2⟩))
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (state r)
      (Spacetime.spray M.metric (state r t)) t ∧ ‖state r t‖ ≤ L :=
    (h.and hL).mono fun _ h' =>
      ⟨h'.1.1.spray_curve M.field.smooth_metric (M.field.invertible _),h'.2⟩
  obtain ⟨Z,hZ,h'⟩ := continue_state M.field.smooth_spray hz
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), AffineAt M.metric (fun s => (Z s).1) (fun s => (Z s).2) t :=
    h'.mono fun _ hs => of_spray_curve hs M.field.smooth_metric (M.field.invertible _)
  have hu : deriv (fun s => (Z s).1) =ᶠ[𝓝 (0:ℝ)] fun s => (Z s).2 :=
    ha.mono fun _ hs => hs.tangent.deriv
  refine ⟨fun t => (Z t).1,hZ.mono (fun _ ht => congrArg Prod.fst ht),?_⟩
  filter_upwards [ha,hu.eventually_nhds] with s hs he
  exact affine_congr hs EventuallyEq.rfl EventuallyEq.rfl (Filter.EventuallyEq.symm he)

variable [LocallyCompactSpace X]

theorem Geodesic.continue_model (h : Geodesic S c b) (hb : 0 < b)
    (M : Model S x) (hx : Tendsto (fun r => (c r).2) (𝓝[>] (0:ℝ)) (𝓝 x)) :
    ∃ r : ℝ → Event, r =ᶠ[𝓝[>] (0:ℝ)] M.path c ∧ Solves M.metric r 0 := by
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_subset M.open_region M.contains
  obtain ⟨p,hp⟩ := h.conserved hb
  obtain ⟨R,hR,hr⟩ := h.model_bounds hp M hK hs
  apply continue_affine M hR
  filter_upwards [Ioo_mem_nhdsGT hb,hx (mem_interior_iff_mem_nhds.mp hi)] with t ht hm
  exact ⟨(h _ ht).model M (hs hm),(hr _ ht hm).2⟩

end StationaryEnds.Completeness.Full
