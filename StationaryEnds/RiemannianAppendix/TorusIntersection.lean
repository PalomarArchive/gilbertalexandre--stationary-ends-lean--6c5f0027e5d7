module

public import StationaryEnds.RiemannianAppendix.TorusPeriods
public import StationaryEnds.RiemannianAppendix.RegularBand

/-!
# Intersection of smooth curves on a parametrized torus

For two disjoint curves, their lifted difference stays away from the
integer lattice on the compact parameter square. Compose each coordinate
with a smooth degree-one circle map whose derivative is supported near
the integers. The resulting two differentials have zero wedge everywhere
on the square. Their periods are unchanged, so the period determinant
vanishes by the integral formula.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

/-- A smooth degree-one staircase with changes confined to the
`ε`-neighborhood of the integers. -/
def staircase (ε x : ℝ) := (round x : ℝ) +
  Real.smoothTransition ((x - round x + ε) / (2*ε))

namespace staircase

variable {ε x : ℝ} (hp : 0 < ε) (hs : ε < 1/2)

include hp hs

theorem chart (k : ℤ) (h : |x-k| < 1-ε) :
    staircase ε x = (k:ℝ) + Real.smoothTransition ((x-k+ε)/(2*ε)) := by
  have hr := abs_le.mp (abs_sub_round x)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have h₃ : (k:ℝ)-2 < round x := by linarith
  have h₄ : (round x : ℝ) < k+2 := by linarith
  have hl : k-2 < round x := by exact_mod_cast h₃
  have hu : round x < k+2 := by exact_mod_cast h₄
  unfold staircase
  rcases (show round x = k-1 ∨ round x = k ∨ round x = k+1 by omega) with e | e | e
  · rw [e] at hr ⊢
    push_cast at hr ⊢
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))]
    ring
  · rw [e]
  · rw [e] at hr ⊢
    push_cast at hr ⊢
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)), Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (by positivity)]
        linarith)]
    ring


theorem local_eq (x : ℝ) : ∃ k : ℤ, staircase ε =ᶠ[𝓝 x] fun y =>
    (k:ℝ) + Real.smoothTransition ((y-k+ε)/(2*ε)) := by
  let k := round x
  have h : |x-k| < 1-ε := by unfold k; linarith [abs_sub_round x]
  refine ⟨k,?_⟩
  have hc : Continuous (fun y : ℝ => |y-k|) := by fun_prop
  filter_upwards [hc.continuousAt (gt_mem_nhds h)] with y hy
  exact chart hp hs k hy

theorem smooth : ContDiff ℝ 2 (staircase ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨k,hk⟩ := local_eq hp hs x
  refine ContDiffAt.congr_of_eventuallyEq ?_ hk
  exact contDiffAt_const.add (Real.smoothTransition.contDiffAt.comp _ (by fun_prop))

theorem integer_shift (x : ℝ) (k : ℤ) :
    staircase ε (x + (k:ℝ)) = staircase ε x + k := by
  have h : |x - round x| < 1-ε := by linarith [abs_sub_round x]
  have h' : |x + k - ((round x+k:ℤ):ℝ)| < 1-ε := by
    push_cast
    rwa [add_sub_add_right_eq_sub]
  rw [chart hp hs _ h',chart hp hs _ h]
  push_cast
  rw [add_sub_add_right_eq_sub]
  ring

theorem constant_away (hx : ε < dist (x : Circle) 0) :
    ∃ c, staircase ε =ᶠ[𝓝 x] fun _ => c := by
  obtain ⟨k,hk⟩ := local_eq hp hs x
  have h : ε < |x-k| := by
    have hz : ((k:ℝ) : Circle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
    exact hx.trans_le (by simpa only [hz,Real.dist_eq] using Sard.circle_dist x k)
  rcases lt_abs.mp h with h | h
  · refine ⟨(k:ℝ)+1,hk.trans ?_⟩
    filter_upwards [lt_mem_nhds (show (k:ℝ)+ε < x by linarith)] with y hy
    rw [Real.smoothTransition.one_of_one_le]
    rw [le_div_iff₀ (by positivity)]
    linarith
  · refine ⟨(k:ℝ)+0,hk.trans ?_⟩
    filter_upwards [gt_mem_nhds (show x < (k:ℝ)-ε by linarith)] with y hy
    rw [Real.smoothTransition.zero_of_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

end staircase

theorem PeriodicLift.squeezed {F : Plane → ℝ} {a b : ℤ} {ε : ℝ}
    (h : PeriodicLift F a b) (hp : 0 < ε) (hs : ε < 1/2) :
    PeriodicLift (staircase ε ∘ F) a b :=
  ⟨(staircase.smooth hp hs).comp h.smooth,
    fun z => by simp only [Function.comp_apply,h.first,staircase.integer_shift hp hs],
    fun z => by simp only [Function.comp_apply,h.second,staircase.integer_shift hp hs]⟩

theorem PeriodicLift.zero_away {F : Plane → ℝ} {a b : ℤ} {ε : ℝ}
    (h : PeriodicLift F a b) (hp : 0 < ε) (hs : ε < 1/2) {z : Plane}
    (hz : ε < dist (F z : Circle) 0) :
    fderiv ℝ (staircase ε ∘ F) z = 0 := by
  obtain ⟨c,hc⟩ := staircase.constant_away hp hs hz
  have he : staircase ε ∘ F =ᶠ[𝓝 z] fun _ => c := hc.comp_tendsto h.smooth.continuous.continuousAt
  rw [he.fderiv_eq]
  simp

theorem PeriodicLift.misses_zero {F G : Plane → ℝ} {a b c d : ℤ}
    (hF : PeriodicLift F a b) (hG : PeriodicLift G c d)
    (h : ∀ z ∈ square, (F z : Circle) = 0 → (G z : Circle) = 0 → False) :
    a*d - b*c = 0 := by
  let m := fun z => max (dist (F z : Circle) 0) (dist (G z : Circle) 0)
  have hc : Continuous m := by
    have h₁ := (AddCircle.continuous_mk' (1:ℝ)).comp hF.smooth.continuous
    have h₂ := (AddCircle.continuous_mk' (1:ℝ)).comp hG.smooth.continuous
    exact (h₁.dist continuous_const).max (h₂.dist continuous_const)
  have hm : ∀ z ∈ square, 0 < m z := by
    intro z hz
    unfold m
    rw [lt_max_iff]
    by_cases he : (F z : Circle) = 0
    · exact Or.inr (dist_pos.mpr (h z hz he))
    · exact Or.inl (dist_pos.mpr he)
  obtain ⟨L,hL,hL'⟩ := isCompact_Icc.exists_forall_le' hc.continuousOn hm
  let ε := min (L/2) (1/4)
  have hp : 0 < ε := lt_min (by positivity) (by norm_num)
  have hs : ε < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hl : ε < L := (min_le_left _ _).trans_lt (by linarith)
  have hw (z : Plane) (hz : z ∈ square) :
      wedge (staircase ε ∘ F) (staircase ε ∘ G) z = 0 := by
    rcases lt_max_iff.mp (hl.trans_le (hL' z hz)) with e | e
    · simp [wedge,hF.zero_away hp hs e]
    · simp [wedge,hG.zero_away hp hs e]
  have hh := (hF.squeezed hp hs).determinant (hG.squeezed hp hs)
  have he : (∫ z in square, wedge (staircase ε ∘ F) (staircase ε ∘ G) z) = 0 := by
    rw [setIntegral_congr_fun (show MeasurableSet square from measurableSet_Icc)
      (show EqOn (wedge (staircase ε ∘ F) (staircase ε ∘ G))
        (fun _ => 0) square from fun _ hz => hw _ hz),integral_zero]
  rw [he] at hh
  exact_mod_cast hh.symm


/-- A smooth lifted loop in angular coordinates, with integer increments
`a,b` over the unit period. -/
structure TorusCurve where
  u : ℝ → ℝ
  v : ℝ → ℝ
  a : ℤ
  b : ℤ
  hu : ContDiff ℝ 2 u
  hv : ContDiff ℝ 2 v
  first : ∀ t, u (t+1) = u t + a
  second : ∀ t, v (t+1) = v t + b

variable {P : Type*} [MetricSpace P]

theorem TorusParameter.integer_shift (T : TorusParameter P) (z : Plane) (k l : ℤ) :
    T.φ (z + ((k:ℝ),(l:ℝ))) = T.φ z := by
  have h₁ : Function.Periodic T.φ (1,0) := T.first
  have h₂ : Function.Periodic T.φ (0,1) := T.second
  have e : ((k:ℝ),(l:ℝ)) = k • ((1,0):Plane) + l • ((0,1):Plane) := by
    ext <;> simp [zsmul_eq_mul]
  rw [e,← add_assoc,h₂.zsmul,h₁.zsmul]

namespace TorusCurve

variable (α β : TorusCurve) (T : TorusParameter P)

def pt (t : ℝ) := T.φ (α.u t,α.v t)

def trace := α.pt T '' Icc 0 1

def dual : Fin 2 → ZMod 2 := ![(α.b:ZMod 2),(α.a:ZMod 2)]

/-- Two disjoint representatives have vanishing algebraic intersection. -/
theorem intersection (h : Disjoint (α.trace T) (β.trace T)) :
    α.a * β.b - α.b * β.a = 0 := by
  let F := fun z : Plane => α.u z.1 - β.u z.2
  let G := fun z : Plane => α.v z.1 - β.v z.2
  have hF : PeriodicLift F α.a (-β.a) := by
    refine ⟨(α.hu.comp contDiff_fst).sub (β.hu.comp contDiff_snd),?_,?_⟩
    · intro z
      simp only [F,Prod.fst_add,Prod.snd_add,α.first,add_zero]
      ring
    · intro z
      simp only [F,Prod.fst_add,Prod.snd_add,β.first,add_zero,Int.cast_neg]
      ring
  have hG : PeriodicLift G α.b (-β.b) := by
    refine ⟨(α.hv.comp contDiff_fst).sub (β.hv.comp contDiff_snd),?_,?_⟩
    · intro z
      simp only [G,Prod.fst_add,Prod.snd_add,α.second,add_zero]
      ring
    · intro z
      simp only [G,Prod.fst_add,Prod.snd_add,β.second,add_zero,Int.cast_neg]
      ring
  have h₀ : ∀ z ∈ square, (F z : Circle) = 0 → (G z : Circle) = 0 → False := by
    intro z hz hu hv
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hu
    obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff _).mp hv
    have hk' : (k:ℝ) = α.u z.1 - β.u z.2 := by simpa [F] using hk
    have hl' : (l:ℝ) = α.v z.1 - β.v z.2 := by simpa [G] using hl
    have he : α.pt T z.1 = β.pt T z.2 := by
      unfold pt
      rw [← T.integer_shift (β.u z.2,β.v z.2) k l]
      congr 1
      ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> linarith
    exact Set.disjoint_left.mp h ⟨z.1,⟨hz.1.1,hz.2.1⟩,he⟩ ⟨z.2,⟨hz.1.2,hz.2.2⟩,rfl⟩
  linarith [hF.misses_zero hG h₀]

theorem disjoint_cup (h : Disjoint (α.trace T) (β.trace T)) : cup2 α.dual β.dual = 0 := by
  have h' := congrArg (fun k : ℤ => (k:ZMod 2)) (α.intersection β T h)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_zero] at h'
  rw [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm] at h'
  exact h'

end TorusCurve


end Cut

end StationaryEnds.RiemannianAppendix
