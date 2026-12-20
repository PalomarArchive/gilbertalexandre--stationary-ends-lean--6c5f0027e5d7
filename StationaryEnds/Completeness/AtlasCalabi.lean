module

public import StationaryEnds.Completeness.AtlasEnergy
public import StationaryEnds.Completeness.CalabiSupport

/-!
# An upper support for squared distance on the manifold

Reparametrize a prescribed minimizing segment onto the unit interval.
Parallel fields along that segment yield the gradient and Laplacian
of an upper support in coordinates around the terminal point. Only
the Ricci bound along the segment is used.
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

open Geometry

variable [T2Space X] [PreconnectedSpace X] {N : X → ℝ} {P Q : Point G D}

def UpperSupport (D : Core A) (P Q : Point G D) : Prop :=
  ∃ (F : E3 → X) (g : E3 → Bil3) (C : MetricConnection g) (v : E3) (H : E3 → ℝ),
    Matches G F g v ∧ F v = Q.val ∧ ContDiff ℝ ∞ H ∧
      (∀ᶠ w in 𝓝 v, dist (project G D (F w)) P ^ 2 ≤ H w) ∧
      H v = dist Q P ^ 2 ∧ C.gradientSq H v = 4 * dist Q P ^ 2 ∧ C.laplace H v ≤ 6

lemma compare_upper (C : MetricConnection g) (F : E3 → X)
    (hs : ContDiff ℝ ∞ q) (hs' : ContDiff ℝ ∞ u) (h : C.Geodesic 0 1 q u)
    (hm : Matches G F g (q 1)) (he : F (q 1) = Q.val)
    (h₁ : ∀ᶠ w in 𝓝 (q 1), dist (project G D (F w)) P ≤ modelDist C w (q 0))
    (h₂ : g (q 1) (u 1) (u 1) = dist Q P ^ 2)
    (h₃ : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ C.ricci (q t) (u t)) :
    UpperSupport D P Q := by
  obtain ⟨B,hB⟩ := C.exists_orthonormal (q 0)
  obtain ⟨W,_,hw,ho⟩ := transport_exists h zero_le_one hB
  let T : ComparisonArc C := ⟨q,u,W,hs,hs',h,hw,ho⟩
  refine ⟨F,g,C,q 1,T.potential,hm,he,T.smooth_potential,?_,T.value.trans h₂,
    T.gradient_sq.trans (congrArg (4 * ·) h₂),T.laplace_le h₃⟩
  filter_upwards [h₁] with w hw
  exact (pow_le_pow_left₀ dist_nonneg hw 2).trans (T.majorizes (physical C) w)

lemma upper_self (h : RicciTail G D L) (hp : P ≠ base G D) : UpperSupport D P P := by
  obtain ⟨i,hi⟩ := A.cover _ (D.outside ((outside_iff _).mpr hp))
  let e := A.patch i
  let v := e.symm P.val
  obtain ⟨g,C,hm⟩ := patch_model G (e.map_target hi)
  have hv : e v = P.val := e.right_inv hi
  have hn : e v ∉ D.carrier := by rw [hv]; exact (outside_iff _).mpr hp
  obtain ⟨U,hU,hu⟩ := hm.local_distance C hn
  refine compare_upper C e (q := fun _ => v) (u := fun _ => 0) contDiff_const contDiff_const
    ⟨fun t _ => hasDerivAt_const _ _,?_⟩ hm hv ?_ ?_ ?_
  · intro t _
    simp only [map_zero,neg_zero]
    exact hasDerivAt_const _ _
  · filter_upwards [hU] with w hw
    rw [← project_val P,dist_project,← hv]
    exact (hu w hw v (mem_of_mem_nhds hU)).le
  · simp
  intro _ _
  exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans ((h.ricci C hm hn).2 0)

lemma rescaled_axis (h : Tube F C γ 0 b) :
    C.Geodesic 0 1 (fun t => axis (b*t)) (fun _ => b • axes 0) := by
  refine ⟨fun t _ => ?_,fun t ht => ?_⟩
  · have hd := (tangent_axis (b*t)).scomp t ((hasDerivAt_id' t).const_mul b)
    rw [mul_one] at hd
    exact hd
  have hm : b*t ∈ Icc 0 b := ⟨mul_nonneg h.increasing.le ht.1,mul_le_of_le_one_right h.increasing.le ht.2⟩
  have he := (h.geodesic.motion _ hm).unique (hasDerivAt_const _ _)
  simp only [neg_eq_zero] at he
  rw [map_smul,map_smul,smul_apply,he,smul_zero,smul_zero,neg_zero]
  exact hasDerivAt_const _ _

lemma upper_segment (h : RicciTail G D L) (H : MinimizingTube F C γ 0 b)
    (h₀ : γ 0 = P) (h₁ : γ b = Q) :
    UpperSupport D P Q := by
  have ht := right_mem_Icc.mpr H.increasing.le
  have hd : dist Q P = b := by
    rw [← h₀,← h₁,H.arc b ht 0 (left_mem_Icc.mpr H.increasing.le),
      sub_zero,abs_of_pos H.increasing]
  have hc := H.central _ (left_mem_Icc.mpr H.increasing.le)
  rw [h₀] at hc
  refine compare_upper C F (q := fun t => axis (b*t)) (u := fun _ => b • axes 0)
    (smooth_axis.comp (contDiff_const.mul contDiff_id)) contDiff_const
    (rescaled_axis H.toTube) ?_ ?_ ?_ ?_ ?_
  · rw [mul_one]
    exact H.agreement b ht
  · rw [mul_one,H.central b ht,h₁]
  · rw [mul_one,mul_zero]
    filter_upwards [H.upper] with w hw
    rw [← project_val P,dist_project,← hc]
    exact hw
  · rw [mul_one,map_smul,map_smul,smul_apply,H.geodesic.unit _ ht,
      smul_eq_mul,smul_eq_mul,mul_one,hd,sq]
  intro t ht
  have hu : b*t ∈ Icc 0 b := ⟨mul_nonneg H.increasing.le ht.1,mul_le_of_le_one_right H.increasing.le ht.2⟩
  exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans
    ((h.ricci C (H.agreement _ hu) (H.away hu)).2 _)

theorem upper_support [ProperSpace (Point G D)] (h : RicciTail G D L)
    (h₀ : dist Q P < dist (base G D) P) : UpperSupport D P Q := by
  by_cases he : P = Q
  · subst Q
    exact upper_self h (fun he => by rw [he] at h₀; exact lt_irrefl _ h₀)
  obtain ⟨γ,hγ,hp,hq⟩ := unit_arc (intermediate G D) P Q
  have hn (t : ℝ) (ht : t ∈ Icc 0 (dist P Q)) : γ t ≠ base G D := by
    intro hb
    have hd := hγ t ht 0 (left_mem_Icc.mpr dist_nonneg)
    rw [hp,hb,sub_zero,abs_of_nonneg ht.1] at hd
    rw [dist_comm Q P,hd] at h₀
    exact h₀.not_ge ht.2
  obtain ⟨F,g,C,H⟩ := hγ.minimizing_tube (dist_pos.mpr he) hn
  exact upper_segment h H hp hq

end StationaryEnds.Completeness.Full
