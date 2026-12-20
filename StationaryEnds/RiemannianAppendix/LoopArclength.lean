module

public import StationaryEnds.RiemannianAppendix.ShortSurvival

/-!
# Arc-length parametrization and metric variation

The short loop furnished by the level argument is rectifiable. Use
its continuous variation as a monotone time change, retaining every
circle period. The resulting Lipschitz loop can be used in the
parallel transport argument.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory


open scoped NNReal

namespace Cut

variable {P Y : Type*} [MetricSpace P] [MetricSpace Y]

theorem variation_bound {p : ℝ → P} {u : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      dist (p t) (p s) ≤ u t - u s) :
    eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal (u 1 - u 0) := by
  apply iSup_le
  rintro ⟨n,x,hx,hm⟩
  have he (i : ℕ) := h _ (hm i) _ (hm (i+1)) (hx (Nat.le_succ i))
  calc
    (∑ i ∈ Finset.range n, edist (p (x (i+1))) (p (x i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (u (x (i+1))-u (x i)) := by
      exact Finset.sum_le_sum (fun i _ => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (he i))
    _ = ENNReal.ofReal (u (x n) - u (x 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg.trans (he i)),
        Finset.sum_range_sub (fun i => u (x i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact sub_le_sub
        (sub_nonneg.mp (dist_nonneg.trans (h _ (hm n) _ (right_mem_Icc.mpr zero_le_one) (hm n).2)))
        (sub_nonneg.mp (dist_nonneg.trans (h _ (left_mem_Icc.mpr zero_le_one) _ (hm 0) (hm 0).1)))

namespace RectLoop

variable (γ : RectLoop P)

def post {s : Set P} {C : ℝ≥0} {f : P → Y} (h : LipschitzOnWith C f s)
    (hs : γ.trace ⊆ s) : RectLoop Y where
  path := f ∘ γ.path
  continuous := h.continuousOn.comp γ.continuous (mapsTo_iff_image_subset.mpr hs)
  closed := congrArg f γ.closed
  finite := h.comp_boundedVariationOn (mapsTo_iff_image_subset.mpr hs) γ.finite

theorem post_length {s : Set P} {C : ℝ≥0} {f : P → Y} (h : LipschitzOnWith C f s)
    (hs : γ.trace ⊆ s) : (γ.post h hs).length ≤ C * γ.length := by
  have hm : MapsTo γ.path (Icc 0 1) s := mapsTo_iff_image_subset.mpr hs
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top γ.finite)
    (h.comp_eVariationOn_le hm)
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at h₁
  exact h₁

theorem zero_constant {f : C(P,Circle)} (h : γ.length = 0) : winding f γ = 0 := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (f (γ.path 0))
  have hl : Lift γ.path f (fun _ => a) 0 1 := by
    refine ⟨continuousOn_const,fun t ht => ?_⟩
    have he : γ.path t = γ.path 0 := dist_le_zero.mp
      ((γ.finite.dist_le ht (left_mem_Icc.mpr zero_le_one)).trans_eq h)
    rw [he]
    exact ha
  apply (Int.cast_eq_zero (α := ℝ)).mp
  rw [winding_eq f γ hl,sub_self]

theorem positive {b : ℕ} {H : Periods P b} (h : H.cls γ ≠ 0) : 0 < γ.length := by
  refine lt_of_le_of_ne γ.length_nonneg (fun he => h ?_)
  funext i
  simp [Periods.cls,γ.zero_constant he.symm]

def travel (t : ℝ) := variationOnFromTo γ.path (Icc 0 1) 0 t

theorem travel_zero : γ.travel 0 = 0 := variationOnFromTo.self _ _ _

theorem travel_one : γ.travel 1 = γ.length := by
  rw [travel,variationOnFromTo.eq_of_le _ _ zero_le_one,inter_self]
  rfl

theorem travel_mono : MonotoneOn γ.travel (Icc 0 1) :=
  variationOnFromTo.monotoneOn γ.finite.locallyBoundedVariationOn (left_mem_Icc.mpr zero_le_one)

theorem travel_cont : ContinuousOn γ.travel (Icc 0 1) := fun t ht =>
  (γ.finite.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le_one) ht).mpr
    (γ.continuous t ht)

theorem travel_le {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (γ.path s) (γ.path t) ≤ |γ.travel s - γ.travel t| := by
  have ha {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : x ≤ y) :
      dist (γ.path x) (γ.path y) ≤ γ.travel y - γ.travel x := by
    have h₁ := variationOnFromTo.add γ.finite.locallyBoundedVariationOn
      (left_mem_Icc.mpr zero_le_one) hx hy
    rw [variationOnFromTo.eq_of_le _ _ h, inter_eq_self_of_subset_right
      (Icc_subset_Icc hx.1 hy.2)] at h₁
    have h₂ := (γ.finite.mono (Icc_subset_Icc hx.1 hy.2)).dist_le
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
    unfold travel
    linarith
  rcases le_total s t with h | h
  · rw [abs_sub_comm]
    exact (ha hs ht h).trans (le_abs_self _)
  rw [dist_comm]
  exact (ha ht hs h).trans (le_abs_self _)

theorem arclength (h : 0 < γ.length) :
    ∃ β : RectLoop P, (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (β.path s) (β.path t) ≤ γ.length * dist s t) ∧
      ∀ f : C(P,Circle), winding f β = winding f γ := by
  let a := fun t => γ.travel t / γ.length
  have a₀ : a 0 = 0 := by simp [a,γ.travel_zero]
  have a₁ : a 1 = 1 := by simp [a,γ.travel_one,h.ne']
  have ha : ContinuousOn a (Icc 0 1) := γ.travel_cont.div_const _
  have ham : MapsTo a (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have hh : MonotoneOn a (Icc 0 1) := fun _ hx _ hy he =>
      div_le_div_of_nonneg_right (γ.travel_mono hx hy he) h.le
    exact ⟨a₀ ▸ hh (left_mem_Icc.mpr zero_le_one) ht ht.1,
      a₁ ▸ hh ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
  have has : Icc (0:ℝ) 1 ⊆ a '' Icc 0 1 := by
    simpa only [a₀,a₁] using intermediate_value_Icc zero_le_one ha
  choose! τ hτ hτ' using fun t (ht : t ∈ Icc (0:ℝ) 1) => has ht
  let p := γ.path ∘ τ
  have he (s : ℝ) (hs : s ∈ Icc 0 1) : p (a s) = γ.path s := by
    have hv := γ.travel_le (hτ _ (ham hs)) hs
    have hd : γ.travel (τ (a s)) = γ.travel s :=
      (div_left_inj₀ h.ne').mp (hτ' _ (ham hs))
    rw [hd,sub_self,abs_zero] at hv
    exact dist_le_zero.mp hv
  have hp : p 0 = p 1 := by
    have h₀ := he 0 (left_mem_Icc.mpr zero_le_one)
    have h₁ := he 1 (right_mem_Icc.mpr zero_le_one)
    rw [a₀] at h₀
    rw [a₁] at h₁
    rw [h₀,h₁,γ.closed]
  have hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (p s) (p t) ≤ γ.length * dist s t := by
    intro s hs t ht
    have hv := γ.travel_le (hτ _ hs) (hτ _ ht)
    have hs' : γ.travel (τ s) = s * γ.length := (div_eq_iff h.ne').mp (hτ' s hs)
    have ht' : γ.travel (τ t) = t * γ.length := (div_eq_iff h.ne').mp (hτ' t ht)
    rw [hs',ht',← sub_mul,abs_mul,abs_of_pos h,mul_comm,← Real.dist_eq] at hv
    exact hv
  have hl' : LipschitzOnWith γ.length.toNNReal p (Icc 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa [Real.coe_toNNReal _ h.le] using hl)
  have hf := hl'.locallyBoundedVariationOn 0 1 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [inter_self] at hf
  let β : RectLoop P := ⟨p,hl'.continuousOn,hp,hf⟩
  refine ⟨β,hl,fun f => ?_⟩
  obtain ⟨u,hu⟩ := Lift.exists_lift β.continuous f.continuous
  have hg : Lift γ.path f (u ∘ a) 0 1 := by
    refine ⟨hu.cont.comp ha ham, fun t ht => ?_⟩
    have hh := hu.coe _ (ham ht)
    change (u (a t) : Circle) = f (p (a t)) at hh
    rwa [he t ht] at hh
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq f β hu,winding_eq f γ hg,Function.comp_apply,Function.comp_apply,a₀,a₁]

end RectLoop

end Cut

end StationaryEnds.RiemannianAppendix
