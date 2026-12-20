module

public import StationaryEnds.RiemannianAppendix.PrimitiveMonodromy

/-!
# Positive interpolation of translated circle coordinates

Interpolate between the original level parameter and its return
map. The resulting strip agrees with the original chart on the
left and its translate on the right, on actual neighborhoods.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive.Cylinder

variable {F : Plane → ℝ} {B : Frame F} (A : Cylinder F B)

def fraction (s : ℝ) := smoothTransition (3*s-1)

theorem fraction_smooth : ContDiff ℝ 2 fraction := by
  unfold fraction
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

def blend (z : Plane) := (1-fraction z.1) * z.2 + fraction z.1 * A.M z.2

theorem blend_smooth : ContDiff ℝ 2 A.blend :=
  ((contDiff_const.sub (fraction_smooth.comp contDiff_fst)).mul contDiff_snd).add
    ((fraction_smooth.comp contDiff_fst).mul (A.M_smooth.comp contDiff_snd))

theorem blend_deriv (s t : ℝ) :
    deriv (fun r => A.blend (s,r)) t = (1-fraction s) + fraction s * deriv A.M t := by
  have he := ((hasDerivAt_id' t).const_mul (1-fraction s)).add
    (((A.M_smooth.differentiable (by simp)) t).hasDerivAt.const_mul (fraction s))
  rw [mul_one] at he
  exact he.deriv

theorem blend_pos :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t, ε ≤ deriv (fun r => A.blend (s,r)) t := by
  have hp : Function.Periodic (deriv A.M) 1 := by
    intro x
    rw [← deriv_comp_add_const,funext A.M_period,deriv_add_const]
  have hc := hp.compact_of_continuous one_ne_zero (A.M_smooth.continuous_deriv (by norm_num))
  obtain ⟨v,⟨t,rfl⟩,ht⟩ := hc.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  let ε := min 1 (deriv A.M t)
  refine ⟨ε,lt_min zero_lt_one (A.M_pos _),fun s u => ?_⟩
  have h₁ : ε ≤ 1 := min_le_left _ _
  have h₂ : ε ≤ deriv A.M u := (min_le_right _ _).trans (ht (mem_range_self u))
  have hs : 0 ≤ fraction s := smoothTransition.nonneg _
  have hs' : fraction s ≤ 1 := smoothTransition.le_one _
  rw [A.blend_deriv]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left h₂ hs]


def adjusted (z : Plane) := A.P (z.1,A.blend z)

theorem adjusted_phase (z : Plane) : F (A.adjusted z) = z.1 := A.phase _

theorem adjusted_smooth : ContDiff ℝ 2 A.adjusted :=
  A.smooth.comp (contDiff_fst.prodMk A.blend_smooth)

theorem adjusted_regular (z : Plane) : Function.Injective (fderiv ℝ A.adjusted z) := by
  obtain ⟨ε,hε,he⟩ := A.blend_pos
  let b (w : Plane) := (w.1,A.blend w)
  have hb : ContDiff ℝ 2 b := contDiff_fst.prodMk A.blend_smooth
  have hi := vertical_injective (A.blend_smooth.differentiable (by simp) z)
    (hε.trans_le (he z.1 z.2)).ne'
  change Function.Injective (fderiv ℝ (A.P ∘ b) z)
  rw [fderiv_comp z (A.smooth.differentiable (by simp) _) (hb.differentiable (by simp) _)]
  exact (A.regular _).comp hi

theorem adjusted_bijective : Function.Bijective A.adjusted := by
  obtain ⟨ε,hε,he⟩ := A.blend_pos
  have hb (s : ℝ) : Function.Bijective (fun t => A.blend (s,t)) :=
    above_of_deriv ((A.blend_smooth.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
      (by simp)) hε (he s)
  refine A.bijective.comp (f := fun z => (z.1,A.blend z)) ⟨?_,?_⟩
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    obtain ⟨rfl,ht⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((hb s).1 ht)
  rintro ⟨s,t⟩
  obtain ⟨u,hu⟩ := (hb s).2 t
  exact ⟨(s,u),Prod.ext rfl hu⟩


theorem adjusted_vertical (s t : ℝ) : A.adjusted (s,t+1) = A.adjusted (s,t) + B.k := by
  have he : A.blend (s,t+1) = A.blend (s,t) + 1 := by
    simp only [blend,A.M_period]
    ring
  rw [adjusted,adjusted,he,A.vertical]

theorem adjusted_horizontal {s : ℝ} (hs : s ∈ Ioo (-(1/3:ℝ)) (1/3)) (t : ℝ) :
    A.adjusted (s+1,t) = A.adjusted (s,t) + B.e := by
  have hl : fraction s = 0 := smoothTransition.zero_of_nonpos (by linarith [hs.2])
  have hr : fraction (s+1) = 1 := smoothTransition.one_of_one_le (by linarith [hs.1])
  simp [adjusted,blend,hl,hr,A.horizontal]

end Cut.Primitive.Cylinder

end StationaryEnds.RiemannianAppendix
