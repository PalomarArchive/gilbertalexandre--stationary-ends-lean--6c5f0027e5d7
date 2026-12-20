module

public import StationaryEnds.Completeness.RouteSubdivision
public import StationaryEnds.Completion.IntrinsicMetric

/-!
# Smooth Euclidean extensions on a compact subregion

Interpolate with a flat metric away from the chosen subregion. A second
cutoff makes the extension uniformly coercive. Thus the same chart
coefficients apply locally in a complete Euclidean model.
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


open Completion.Geometry

variable {g : E3 → Bil3} {K U : Set E3}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem extend_metric (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (h₁ : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (h₂ : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (h₃ : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) :
    ∃ (g' : E3 → Bil3) (_ : MetricConnection g'), Coercive g' ∧
      ∀ x ∈ K, g' =ᶠ[𝓝 x] g := by
  obtain ⟨L,hL,hsL,hLU⟩ := exists_compact_between hK hU hs
  obtain ⟨M,hM,hsM,hMU⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ,hχ,_,hc,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hL.isClosed hsM
  let g₀ := fun x => (χ x)^2 • g x + (1 - χ x)^2 • flatMetric
  have hg (x v w : E3) : g₀ x v w = χ x ^ 2 * g x v w + (1 - χ x)^2 * ⟪v,w⟫ := rfl
  have hz (x : E3) (hx : x ∉ M) : χ x = 0 := by
    apply Function.notMem_support.mp
    rw [hc]
    exact fun h => hx (interior_subset h)
  have he₀ (x : E3) (hx : x ∉ M) : g₀ x = flatMetric := by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    simp only [hg,hz x hx,sub_zero,one_pow,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,zero_add]
    rfl
  have hd : ContDiff ℝ ∞ g₀ := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · simp_rw [hg]
      exact (((hχ.contDiffAt).pow 2).mul
        (((h₁ x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
        (((contDiffAt_const.sub hχ.contDiffAt).pow 2).mul contDiffAt_const)
    have hn : x ∈ Mᶜ := fun h => hx (hMU h)
    apply (contDiffAt_const (c := flatMetric v w)).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hn] with y hy
    simp only [he₀ y hy]
  have hy (x v w : E3) : g₀ x v w = g₀ x w v := by
    by_cases hx : x ∈ U
    · rw [hg,hg,h₂ _ hx,real_inner_comm]
    rw [he₀ x (fun h => hx (hMU h))]
    exact real_inner_comm w v
  have hp (x v : E3) (hv : v ≠ 0) : 0 < g₀ x v v := by
    rw [hg,real_inner_self_eq_norm_sq]
    by_cases hx : χ x = 0
    · simpa [hx] using sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hu : x ∈ U := hMU (by_contra fun h => hx (hz x h))
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hx) (h₃ _ hu _ hv))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨g',C,hc',_,he'⟩ := auxiliary_metric (leviCivita hd hy hp) hK
  refine ⟨g',C,hc',fun x hx => (he' x hx).trans ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hsL hx)] with y hy
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [hg,(he y).mp hy,sub_self,one_pow,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_mul,add_zero]

lemma Riemannian.model (G : Riemannian A) {p : E3} (hp : p ∈ (A.patch i).source) :
    ∃ (g' : E3 → Bil3) (_ : MetricConnection g'), Coercive g' ∧ g' =ᶠ[𝓝 p] G.form i := by
  obtain ⟨g',C,hc,h⟩ := extend_metric isCompact_singleton (A.patch i).open_source
    (singleton_subset_iff.mpr hp) (G.smooth i) (G.symm i) (G.pos i)
  exact ⟨g',C,hc,h p rfl⟩

def modelDist {g : E3 → Bil3} (C : MetricConnection g) (v w : E3) :=
  dist (chart C v) (chart C w)

variable {C : MetricConnection g} {v w p : E3} {r : ℝ}

lemma modelDist_left (C : MetricConnection g) (p : E3) : Continuous (fun v => modelDist C v p) :=
  (chart C).continuous.dist continuous_const

lemma modelDist_comm (C : MetricConnection g) (v w : E3) :
    modelDist C v w = modelDist C w v := dist_comm _ _

lemma model_ball (C : MetricConnection g) (h : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ∀ w, modelDist C w p < r → w ∈ U := by
  have hm := (chart C).symm.continuous.continuousAt (x := chart C p)
  rw [ContinuousAt,(chart C).symm_apply_apply] at hm
  obtain ⟨r,hr,hb⟩ := (Metric.mem_nhds_iff (x := chart C p)).mp (hm h)
  refine ⟨r,hr,fun w hw => ?_⟩
  have hh := hb (show chart C w ∈ ball (chart C p) r from hw)
  change (chart C).symm ((chart C) w) ∈ U at hh
  rwa [(chart C).symm_apply_apply] at hh

lemma model_compare
    (h : ∀ w, modelDist C w v < r → w ∈ (A.patch i).source ∧ g w = G.form i w)
    (hw : modelDist C v w < r) :
    intrinsic G (A.patch i v) (A.patch i w) ≤ ENNReal.ofReal (modelDist C v w) := by
  have hc : ∀ d ∈ Ioo (modelDist C v w) r, ∃ l < d, Route G ∅ (A.patch i v) (A.patch i w) l := by
    intro d hd
    obtain ⟨q,u,hq,h₀,h₁,he⟩ := approximates C (chart C v) (chart C w) d hd.1
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        q t ∈ (A.patch i).source ∧ g (q t) = G.form i (q t) := by
      have hl := (Blowdown.split_length (physical C) hq ht).trans_lt (he.trans hd.2)
      rw [h₀] at hl
      exact h _ ((le_add_of_nonneg_right dist_nonneg).trans_lt hl)
    have ha : Arc A i 0 1 q u := ⟨zero_le_one,hq,fun _ ht => (hb _ ht).1⟩
    have hh : G.length i 0 1 q u < d := by
      refine lt_of_eq_of_lt (intervalIntegral.integral_congr ?_) he
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simp only [speed,(hb _ ht).2]
    have hr := Route.chart (G := G) (K := ∅) ha
    rw [(chart C).injective h₀,(chart C).injective h₁] at hr
    exact ⟨_,hh,hr⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between hw
  obtain ⟨l,_,hl⟩ := hc d ⟨h₁,h₂⟩
  have hf := (intrinsic_le hl).trans_lt ENNReal.ofReal_lt_top
  have hn : 0 ≤ modelDist C v w := dist_nonneg
  rw [ENNReal.le_ofReal_iff_toReal_le hf.ne hn]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hw (lt_add_of_pos_right _ hε))
  obtain ⟨_,he,hl⟩ := hc δ ⟨hδ,(lt_min_iff.mp hδ').1⟩
  exact (ENNReal.le_ofReal_iff_toReal_le hf.ne (add_nonneg hn hε.le)).mp
    ((intrinsic_le hl).trans (ENNReal.ofReal_le_ofReal (he.trans (lt_min_iff.mp hδ').2).le))

lemma model_upper (C : MetricConnection g) (hp : p ∈ (A.patch i).source)
    (he : g =ᶠ[𝓝 p] G.form i) :
    ∀ᶠ w in 𝓝 p, intrinsic G (A.patch i p) (A.patch i w) ≤
      ENNReal.ofReal (modelDist C w p) := by
  obtain ⟨r,hr,h⟩ := model_ball C (inter_mem ((A.patch i).open_source.mem_nhds hp) he)
  have hh : modelDist C p p < r := by simpa [modelDist] using hr
  filter_upwards [(modelDist_left C p).continuousAt.eventually (gt_mem_nhds hh)] with w hw
  rw [modelDist_comm]
  exact model_compare h (by rw [modelDist_comm]; exact hw)

lemma distance_small (G : Riemannian A) (D : Core A) (x : X) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, G.distance D x y < r := by
  by_cases hx : x ∈ A.boundary
  · filter_upwards [mem_interior_iff_mem_nhds.mp (D.neighborhood hx)] with y hy
    exact (Riemannian.distance_le (.jump (interior_subset (D.neighborhood hx)) hy)).trans_lt hr
  obtain ⟨i,hi⟩ := A.cover x hx
  let e := A.patch i
  let p := e.symm x
  have hp := e.map_target hi
  obtain ⟨g,C,_,he⟩ := G.model hp
  have hu := model_upper C hp he
  have hh : modelDist C p p < r := by simpa [modelDist] using hr
  have hm := (modelDist_left C p).continuousAt.eventually (gt_mem_nhds hh)
  filter_upwards [e.open_target.mem_nhds hi,(e.continuousAt_symm hi).eventually hu,
    (e.continuousAt_symm hi).eventually hm] with y hy ha hb
  rw [e.right_inv hi,e.right_inv hy] at ha
  have : ENNReal.ofReal (G.distance D x y) < ENNReal.ofReal r :=
    (distance_le_intrinsic _ _ _ _).trans_lt (ha.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hb))
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mp this

lemma continuous_distance [PreconnectedSpace X] (G : Riemannian A) (D : Core A) (x : X) :
    Continuous fun y => G.distance D y x := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [distance_small G D y hε] with z hz
  rw [Real.dist_eq,abs_sub_comm]
  exact (G.abs_sub_le _ _ _ _).trans_lt hz

end StationaryEnds.Completeness.Full
