module

public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# Jointly smooth autonomous flows

Running the vector field for a variable time is equivalent to adjoining a
constant scalar parameter to the initial data and multiplying the vector
field by that scalar. Uniqueness identifies all these solutions on their
common segments, including terminal points. This gives smoothness in time
and in the initial point together, and a group of smooth translations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Evolutions

open Set Filter Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

structure FullFlow (f : E → E) where
  map : E × ℝ → E
  smooth : ContDiff ℝ ∞ map
  zero : ∀ v, map (v,0) = v
  solve : ∀ v t, HasDerivAt (fun s => map (v,s)) (f (map (v,t))) t

def timeField (f : E → E) (p : E × ℝ) : E × ℝ := (p.2 • f p.1,0)

theorem timeField_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (timeField f) := by
  unfold timeField
  fun_prop

theorem timeField_const {T : ℝ} {v : E × ℝ} {y : ℝ → E × ℝ} (hy : y 0 = v)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt y (timeField f (y t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (y t).2 = v.2 := by
  have hd' (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun u => (y u).2) 0 s :=
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd' s hs).hasDerivWithinAt) (C := 0) (by simp) t ht
  simpa [hy, sub_eq_zero] using he

theorem timeField_bound {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    LocalBounds (timeField f) 1 := by
  intro p
  have hM := (norm_nonneg _).trans (hb 0)
  let K := ‖p‖ + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hv (v : E × ℝ) (h : v ∈ closedBall p 1) : ‖v‖ ≤ K := by
    simpa [K, add_comm] using (dist_triangle v p 0).trans
      (add_le_add_left (mem_closedBall.mp h) (dist p 0))
  refine ⟨closedBall p 1, closedBall_mem_nhds p zero_lt_one, K + K * M + 1,
    fun v h => (hv v h).trans_lt (by linarith [mul_nonneg hK hM]), ?_⟩
  intro v h t ht y hy hd
  have hb' (s : ℝ) (hs : s ∈ Ico 0 t) : ‖timeField f (y s)‖ ≤ K * M := by
    have h₂ : ‖v.2‖ ≤ K := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hv v h)
    rw [timeField, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      timeField_const hy hd (Ico_subset_Icc_self hs), norm_smul]
    exact mul_le_mul h₂ (hb _) (norm_nonneg _) hK
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) hb' t (right_mem_Icc.mpr ht.1)
  rw [hy, sub_zero] at hl
  have hu := hl.trans (mul_le_of_le_one_right (mul_nonneg hK hM) ht.2)
  linarith [norm_le_norm_sub_add (y t) v, hv v h]

theorem smooth_flow_of_local_bounds [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    (hb : LocalBounds (timeField f) 1) : Nonempty (FullFlow f) := by
  obtain ⟨y,hy,hd,hs⟩ := smooth_solution_of_local_bounds zero_le_one (timeField_smooth hf) hb
  let X := fun x a s => (y (x,a) s).1
  have hX (x : E) (a : ℝ) : X x a 0 = x := by simp [X, hy]
  have hD (x : E) (a s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (X x a) (a • f (X x a s)) s := by
    have h₀ := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s (hd (x,a) s h)
    change HasDerivAt (X x a) ((y (x,a) s).2 • f (X x a s)) s at h₀
    rwa [timeField_const (hy (x,a)) (hd (x,a)) h] at h₀
  let Φ : E × ℝ → E := fun p => X p.1 p.2 1
  have hΦ : ContDiff ℝ ∞ Φ := (hs _ (right_mem_Icc.mpr zero_le_one)).fst
  have hscale (x : E) (a s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Φ (x,s*a) = X x a s := by
    have hv (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun r => X x a (s*r)) ((s*a) • f (X x a (s*r))) r := by
      have hr' : s*r ∈ Icc (0:ℝ) 1 :=
        ⟨mul_nonneg h.1 hr.1, (mul_le_of_le_one_left hr.1 h.2).trans hr.2⟩
      have h' : HasDerivAt (fun r => s*r) s r := by
        simpa using (hasDerivAt_id' r).const_mul s
      rw [← smul_smul]
      exact (hD x a _ hr').scomp r h'
    have he := solution_unique (hf.const_smul (s*a)) (hD x (s*a)) hv (by simp [hX])
      (right_mem_Icc.mpr zero_le_one)
    simpa only [mul_one] using he
  refine ⟨⟨Φ,hΦ,fun x => ?_,fun x t => ?_⟩⟩
  · simpa [hX] using hscale x 1 0 (left_mem_Icc.mpr zero_le_one)
  let u := fun r => Φ (x,r)
  have hs' : ContDiff ℝ ∞ u := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hstep (a : ℝ) (ha : a ≠ 0) (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt u (f (u (s*a))) (s*a) := by
    have ht : HasDerivAt (fun r => r*a) a s := by
      simpa using (hasDerivAt_id' s).mul_const a
    have hu : HasDerivAt u (deriv u (s*a)) (s*a) :=
      (hs'.differentiable (by simp) (s*a)).hasDerivAt
    have h₁ : HasDerivAt (fun r => u (r*a)) (a • deriv u (s*a)) s := by
      simpa only [Function.comp_def] using hu.scomp s ht
    have h₂ : HasDerivWithinAt (fun r => u (r*a)) (a • f (X x a s)) (Icc 0 1) s :=
      (hD x a s h).hasDerivWithinAt.congr (fun r hr => hscale x a r hr) (hscale x a s h)
    have hi := uniqueDiffOn_Icc zero_lt_one s h
    have he := smul_right_injective E ha
      ((h₁.hasDerivWithinAt.derivWithin hi).symm.trans (h₂.derivWithin hi))
    rwa [he, ← hscale x a s h] at hu
  by_cases ht : t = 0
  · subst t
    simpa only [zero_mul] using hstep 1 one_ne_zero 0 (left_mem_Icc.mpr zero_le_one)
  simpa only [one_mul] using hstep t ht 1 (right_mem_Icc.mpr zero_le_one)

theorem smooth_flow_of_bound [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (hb : ∀ v, ‖f v‖ ≤ M) : Nonempty (FullFlow f) :=
  smooth_flow_of_local_bounds hf (timeField_bound hb)

theorem smooth_flow_of_compact [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Nonempty (FullFlow f) := by
  obtain ⟨_,hb⟩ := hf.continuous.bounded_above_of_compact_support hc
  exact smooth_flow_of_bound hf hb

theorem smooth_local_flow [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (x : E) :
    ∃ Y : E × ℝ → E, ContDiff ℝ ∞ Y ∧ (∀ v, Y (v,0) = v) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), HasDerivAt (fun t => Y (p.1,t)) (f (Y p)) p.2 := by
  obtain ⟨χ, hs, _, hc, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := x) (ε := 2)) isClosed_closedBall
    (closedBall_subset_ball one_lt_two)
  have hk : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hc]
    exact (isCompact_closedBall x 2).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨Y⟩ := smooth_flow_of_compact (f := χ • f) (hs.smul hf) hk.smul_right
  refine ⟨Y.map,Y.smooth,Y.zero,?_⟩
  have ht := Y.smooth.continuous.tendsto (x,0)
  rw [Y.zero] at ht
  filter_upwards [ht.eventually (closedBall_mem_nhds x zero_lt_one)] with p hp
  have hy := Y.solve p.1 p.2
  change HasDerivAt (fun s => Y.map (p.1,s)) (χ (Y.map p) • f (Y.map p)) p.2 at hy
  rw [(he _).mp hp,one_smul] at hy
  exact hy

theorem global_unique (hf : ContDiff ℝ ∞ f) {u v : ℝ → E}
    (hu : ∀ t, HasDerivAt u (f (u t)) t)
    (hv : ∀ t, HasDerivAt v (f (v t)) t)
    (he : u 0 = v 0) : u = v := by
  funext t
  rcases le_total 0 t with ht|ht
  · exact solution_unique hf (fun s _ => hu s) (fun s _ => hv s) he (right_mem_Icc.mpr ht)
  have rev (w : ℝ → E) (hw : ∀ s, HasDerivAt w (f (w s)) s) (s : ℝ) :
      HasDerivAt (fun r => w (-r)) (-f (w (-s))) s := by
    simpa [Function.comp_def] using (hw (-s)).scomp s (hasDerivAt_id' s).neg
  simpa using solution_unique hf.neg (fun s _ => rev u hu s) (fun s _ => rev v hv s)
    (by simpa using he) (right_mem_Icc.mpr (neg_nonneg.mpr ht))

namespace FullFlow

variable (F : FullFlow f) (hf : ContDiff ℝ ∞ f)
include hf

theorem compose (v : E) (t s : ℝ) : F.map (F.map (v,t),s) = F.map (v,t+s) := by
  have hd (s : ℝ) :
      HasDerivAt (fun u => F.map (v,t+u)) (f (F.map (v,t+s))) s := by
    simpa [Function.comp_def] using (F.solve v (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
  exact congrFun (global_unique hf (F.solve (F.map (v,t))) hd (by simp [F.zero])) s

theorem cancel (v : E) (t : ℝ) : F.map (F.map (v,t),-t) = v := by
  rw [F.compose hf, add_neg_cancel, F.zero]

theorem invertible (t : ℝ) : Function.Bijective (fun v => F.map (v,t)) := by
  refine ⟨Function.LeftInverse.injective (g := fun v => F.map (v,-t)) (fun v => F.cancel hf v t),
    fun v => ⟨F.map (v,-t),?_⟩⟩
  simpa using F.cancel hf v (-t)

end FullFlow

end StationaryEnds.RiemannianAppendix.Evolutions
