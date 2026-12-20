module

public import StationaryEnds.RiemannianAppendix.SpinDefining

/-!
# A periodic transverse field from short coordinate chords
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {S : Set E3} {f : E3 → ℝ} {Y N : Plane → E3}

private theorem reduce_periods {P : Plane → Prop}
    (h₁ : Function.Periodic P (1,0)) (h₂ : Function.Periodic P (0,1))
    (h : ∀ z ∈ square, P z) (z : Plane) : P z := by
  have ht : z - ⌊z.1⌋ • ((1,0):Plane) - ⌊z.2⌋ • ((0,1):Plane) =
      (Int.fract z.1,Int.fract z.2) := by
    ext <;> simp
  have hs : (Int.fract z.1,Int.fract z.2) ∈ square :=
    ⟨⟨Int.fract_nonneg _,Int.fract_nonneg _⟩,(Int.fract_lt_one _).le,(Int.fract_lt_one _).le⟩
  have hp := h _ hs
  rwa [← ht,h₂.sub_zsmul_eq,h₁.sub_zsmul_eq] at hp

private theorem transverse_ne {n : E3} {L : Plane →L[ℝ] E3}
    (hu : ‖n‖ = 1) (hi : Function.Injective L) (ho : ∀ v, ⟪n,L v⟫ = 0) (s : ℝ) :
    ⟪cross (L (s,1)) n,L (1,0)⟫ ≠ 0 := by
  have h₀ : L (1,0) ≠ 0 := fun he => by
    have h := hi (he.trans (map_zero L).symm)
    simpa using congrArg Prod.fst h
  have hp : Pair n (normal (L (1,0))) :=
    ⟨hu,normal_unit h₀,by rw [normal,real_inner_smul_right,ho,mul_zero]⟩
  intro he
  have ht : ⟪cross n (normal (L (1,0))),L (s,1)⟫ = 0 := by
    rw [cross_dot,triple_cycle,triple_cycle,← cross_dot,normal,real_inner_smul_right,he,mul_zero]
  have he' := hp.expand (L (s,1))
  rw [ho,ht,zero_smul,zero_smul,zero_add,add_zero] at he'
  unfold normal at he'
  rw [smul_smul,← map_smul] at he'
  simpa using congrArg Prod.snd (hi he')

private def tested (Y N : Plane → E3) (r : ℝ) (z : Plane) : Prop :=
  let v := fderiv ℝ Y (z + r • (1,0)) (1,0)
  0 < ⟪fderiv ℝ Y z (1,0),v⟫ ∧
  ⟪cross (fderiv ℝ Y z (0,1)) (N z),v⟫ ≠ 0 ∧
  ⟪cross (fderiv ℝ Y z (1,1)) (N z),v⟫ ≠ 0

private theorem tested_periodic (hY : Differentiable ℝ Y) {a : Plane}
    (h : Function.Periodic Y a) (hN : Function.Periodic N a) (r : ℝ) :
    Function.Periodic (tested Y N r) a := by
  intro z
  unfold tested
  rw [add_right_comm z a,periodic_derivative h (hY _),periodic_derivative h (hY _),hN]

private theorem tested_strip
    (hY : ContDiff ℝ 2 Y) (h₁ : Function.Periodic Y (1,0)) (h₂ : Function.Periodic Y (0,1))
    (hi : ∀ z, Function.Injective (fderiv ℝ Y z))
    (hN : Continuous N) (hp : Function.Periodic N (1,0)) (hq : Function.Periodic N (0,1))
    (hu : ∀ z, ‖N z‖ = 1) (ho : ∀ z v, ⟪N z,fderiv ℝ Y z v⟫ = 0) :
    ∃ d > (0:ℝ), ∀ r ∈ Icc (0:ℝ) d, ∀ z, tested Y N r z := by
  have ha (z : Plane) : ∀ᶠ w : ℝ × Plane in 𝓝 (0,z), tested Y N w.1 w.2 := by
    have hc := hY.continuous_fderiv (by simp)
    let V := fun w : ℝ × Plane => fderiv ℝ Y (w.2 + w.1 • (1,0)) (1,0)
    have hv : Continuous V := by unfold V; fun_prop
    have ht : Continuous (fun w : ℝ × Plane => ⟪fderiv ℝ Y w.2 (1,0),V w⟫) := by
      apply Continuous.inner _ hv
      fun_prop
    have h₀ : fderiv ℝ Y z (1,0) ≠ 0 := fun he => by
      have h := hi z (he.trans (map_zero _).symm)
      simpa using congrArg Prod.fst h
    have h₀' : 0 < ⟪fderiv ℝ Y z (1,0),V (0,z)⟫ := by
      simpa only [V,zero_smul,add_zero,real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h₀)
    have hh (s : ℝ) : ∀ᶠ w : ℝ × Plane in 𝓝 (0,z),
        ⟪cross (fderiv ℝ Y w.2 (s,1)) (N w.2),V w⟫ ≠ 0 := by
      have hc' : Continuous (fun w : ℝ × Plane =>
          ⟪cross (fderiv ℝ Y w.2 (s,1)) (N w.2),V w⟫) := by
        simp_rw [cross_eq]
        apply Continuous.inner _ hv
        fun_prop
      exact hc'.continuousAt.eventually_ne (by
        simpa only [V,zero_smul,add_zero] using transverse_ne (hu z) (hi z) (ho z) s)
    exact (ht.continuousAt.eventually (lt_mem_nhds h₀')).and ((hh 0).and (hh 1))
  obtain ⟨d,hd,hh⟩ := uniform_strip (P := tested Y N) ha
  have h := hY.differentiable (by simp)
  exact ⟨d,hd,fun r hr => reduce_periods (tested_periodic h h₁ hp r)
    (tested_periodic h h₂ hq r) (hh r hr)⟩

private def difference (Y : Plane → E3) (d : ℝ) (z : Plane) := Y (z+d • (1,0)) - Y z

private theorem difference_periodic {a : Plane} (h : Function.Periodic Y a) (d : ℝ) :
    Function.Periodic (difference Y d) a := by
  intro z
  unfold difference
  rw [add_right_comm z a,h,h]

private theorem first_derivative (hY : Differentiable ℝ Y) (z : Plane) (r : ℝ) :
    HasDerivAt (fun t : ℝ => Y (z + t • (1,0))) (fderiv ℝ Y (z + r • (1,0)) (1,0)) r := by
  refine (hY _).hasFDerivAt.comp_hasDerivAt r ?_
  simpa only [one_smul] using (((hasDerivAt_id' r).smul_const ((1,0):Plane)).const_add z)

private theorem difference_positive (hY : Differentiable ℝ Y) {d : ℝ} (hd : 0 < d)
    (hh : ∀ r ∈ Icc (0:ℝ) d, ∀ z, tested Y N r z) (z : Plane) :
    0 < ⟪fderiv ℝ Y z (1,0),difference Y d z⟫ := by
  rw [difference,inner_sub_right,sub_pos]
  let v := fderiv ℝ Y z (1,0)
  have ht (r) : HasDerivAt (fun t : ℝ => ⟪v,Y (z + t • (1,0))⟫)
      ⟪v,fderiv ℝ Y (z + r • (1,0)) (1,0)⟫ r := by
    simpa only [inner_zero_left,add_zero] using
      ((hasDerivAt_const r v).inner ℝ (first_derivative hY z r))
  simpa only [zero_smul,add_zero] using pos_increment hd (fun r hr =>
    ⟨ht r,(hh r hr z).1⟩)

private theorem difference_transverse (hY : Differentiable ℝ Y) {d : ℝ} (hd : 0 < d)
    (hh : ∀ r ∈ Icc (0:ℝ) d, ∀ z, tested Y N r z)
    (z : Plane) (s : ℝ) (hs : s = 0 ∨ s = 1) :
    ⟪cross (fderiv ℝ Y z (s,1)) (N z),difference Y d z⟫ ≠ 0 := by
  let γ := fun t : ℝ => Y (z + t • (1,0))
  have hc : Differentiable ℝ γ := fun r => (first_derivative hY z r).differentiableAt
  have hh' (r) (hr : r ∈ Icc (0:ℝ) d) :
      ⟪cross (fderiv ℝ Y z (s,1)) (N z),deriv γ r⟫ ≠ 0 := by
    rw [show deriv γ r = _ from (first_derivative hY z r).deriv]
    rcases hs with rfl|rfl
    · exact (hh r hr z).2.1
    exact (hh r hr z).2.2
  simpa only [γ,difference,zero_smul,add_zero] using
    nonzero_increment hc hd.ne' (right_mem_Icc.mpr hd.le) (left_mem_Icc.mpr hd.le) hh'

private theorem adapt_positive {n w v : E3}
    (h : 0 < ⟪v,w⟫) (ho : ⟪n,v⟫ = 0) (hn : projectOut n w ≠ 0) :
    0 < ⟪adapt n w,v⟫ := by
  rw [adapt,normal,real_inner_smul_left]
  apply mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn))
  rw [projectOut,inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero,real_inner_comm]
  exact h

private theorem adapt_transverse {n w v : E3}
    (h : ⟪cross v n,w⟫ ≠ 0) (hn : projectOut n w ≠ 0) :
    ⟪cross n (adapt n w),v⟫ ≠ 0 := by
  rw [cross_dot,triple_cycle,triple_cycle,← cross_dot,adapt,normal,real_inner_smul_right]
  apply mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn))
  rw [projectOut,inner_sub_right,real_inner_smul_right,cross_dot_right,mul_zero,sub_zero]
  exact h

/-- The projection of a sufficiently short first-coordinate chord has
the required regularity even when the first tangent is only C¹. -/
theorem reference_exists
    (hY : ContDiff ℝ 2 Y) (h₁ : Function.Periodic Y (1,0)) (h₂ : Function.Periodic Y (0,1))
    (hi : ∀ z, Function.Injective (fderiv ℝ Y z))
    (hN : ContDiff ℝ 2 N) (hp : Function.Periodic N (1,0)) (hq : Function.Periodic N (0,1))
    (hu : ∀ z, ‖N z‖ = 1) (ho : ∀ z v, ⟪N z,fderiv ℝ Y z v⟫ = 0) :
    ∃ Z : Plane → E3, Reference Y N Z := by
  obtain ⟨d,hd,hh⟩ := tested_strip hY h₁ h₂ hi hN.continuous hp hq hu ho
  have h := hY.differentiable (by simp)
  have hn (z : Plane) : projectOut (N z) (difference Y d z) ≠ 0 :=
    projectOut_nonzero ((real_inner_comm _ _).trans (ho z (1,0)))
      (difference_positive h hd hh z).ne'
  refine ⟨fun z => adapt (N z) (difference Y d z),?_,?_,?_,fun z => adapt_pair (hu z) (hn z),
    fun z => adapt_positive (difference_positive h hd hh z) (ho z _) (hn z),
    fun z => adapt_transverse (difference_transverse h hd hh z 0 (Or.inl rfl)) (hn z),
    fun z => adapt_transverse (difference_transverse h hd hh z 1 (Or.inr rfl)) (hn z)⟩
  · have hs : ContDiff ℝ 2 (difference Y d) := by unfold difference; fun_prop
    exact contDiff_iff_contDiffAt.mpr fun z =>
      smooth_adapt (by simp) hN.contDiffAt hs.contDiffAt (hn z)
  · intro z
    simp only [hp z,difference_periodic h₁ d z]
  intro z
  simp only [hq z,difference_periodic h₂ d z]

theorem Defining.reference_exists (h : Defining S Y f) :
    ∃ Z : Plane → E3, Reference Y (inward Y f) Z :=
  Spin.reference_exists h.smooth h.first h.second h.immersion h.inward_smooth
    h.inward_first h.inward_second h.inward_unit h.orth

end StationaryEnds.RiemannianAppendix.Cut.Spin
