module

public import StationaryEnds.RiemannianAppendix.SpinCritical
public import StationaryEnds.RiemannianAppendix.BoundedCocycle

/-!
# Smooth angular representatives near the closure of the interior

Local real-valued lifts differ by integers on overlapping positive
sets. To extend them to a full neighborhood, average with a second
partition whose supports lie strictly inside these sets. This gives
smooth representatives modulo the same integral cocycle. The first
two derivatives on the closed region are independent of the extension.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut.PhasePatch

variable {n : ℕ} {S : Set E3} {c : Cochain n} {x : E3}

/-- Local representatives on every positive set of the original
partition, before making the transitions exact on a neighborhood. -/
structure Patches (S : Set E3) (c : Cochain n) where
  ψ : Fin n → E3 → ℝ
  a : Fin n → E3 → ℝ
  smooth : ∀ i x, x ∈ S → ContDiffAt ℝ ∞ (ψ i) x
  regular : ∀ i x, x ∈ S → ContDiffAt ℝ ∞ (a i) x
  total : ∀ x ∈ S, ∑ i, ψ i x = 1
  overlap : ∀ x ∈ S, ∀ i j, 0 < ψ i x → 0 < ψ j x → a i x - a j x = c i j

namespace Patches

variable (A : Patches S c)

def weight (i : Fin n) (x : E3) := smoothTransition (2 * ((n : ℝ) + 1) * A.ψ i x - 1)

def active (x : E3) := ∃ i, 0 < A.weight i x

theorem large (hx : x ∈ S) : A.active x := by
  have ht : ∃ i, 1 < ((n:ℝ)+1) * A.ψ i x := by
    by_contra! hh
    have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    rw [← Finset.mul_sum,A.total x hx,mul_one] at he
    simp at he
    exact zero_lt_one.not_ge he
  obtain ⟨i,hi⟩ := ht
  refine ⟨i,?_⟩
  rw [weight,smoothTransition.one_of_one_le (by linarith)]
  exact zero_lt_one

theorem compatible (i : Fin n) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, A.weight i y ≠ 0 → 0 < A.ψ i x := by
  by_cases h : 0 < A.ψ i x
  · exact Eventually.of_forall fun _ _ => h
  have he : 2 * ((n:ℝ)+1) * A.ψ i x - 1 < 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ((n:ℝ)+1))
      (le_of_not_gt h)]
  have hc : ContinuousAt (fun y => 2 * ((n:ℝ)+1) * A.ψ i y - 1) x :=
    (continuousAt_const.mul (A.smooth i x hx).continuousAt).sub continuousAt_const
  filter_upwards [hc (gt_mem_nhds he)] with y hy
  exact fun h' => False.elim (h' (smoothTransition.zero_of_nonpos (le_of_lt hy)))


def mass (x : E3) := ∑ i, A.weight i x

theorem mass_pos {y : E3} (hy : A.active y) : 0 < A.mass y := by
  obtain ⟨i,hi⟩ := hy
  exact Finset.sum_pos' (fun j _ => smoothTransition.nonneg _) ⟨i,Finset.mem_univ _,hi⟩

theorem smooth_weight (i : Fin n) (hx : x ∈ S) : ContDiffAt ℝ ∞ (A.weight i) x :=
  smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_const.mul (A.smooth i x hx)).sub contDiffAt_const)

def sectionValue (i : Fin n) (x : E3) : ℝ :=
  (∑ j, A.weight j x * (A.a j x + c i j)) / A.mass x

theorem smooth_section (i : Fin n) (hx : x ∈ S) : ContDiffAt ℝ ∞ (A.sectionValue i) x :=
  (ContDiffAt.sum (fun j _ =>
    (A.smooth_weight j hx).mul ((A.regular j x hx).add contDiffAt_const))).div
    (ContDiffAt.sum (fun j _ => A.smooth_weight j hx)) (A.mass_pos (A.large hx)).ne'

theorem value {i : Fin n} (hx : x ∈ S) (hi : 0 < A.ψ i x) :
    A.sectionValue i x = A.a i x := by
  rw [sectionValue,div_eq_iff (A.mass_pos (A.large hx)).ne',mul_comm,mass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : A.weight j x = 0
  · rw [hj,zero_mul,zero_mul]
  exact congrArg (A.weight j x * ·)
    (by linarith [A.overlap x hx i j hi ((A.compatible j hx).self_of_nhds hj)])


def Good (x y : E3) := A.active y ∧ ∀ j, A.weight j y ≠ 0 → 0 < A.ψ j x

theorem good (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, A.Good x y := by
  obtain ⟨i,hi⟩ := A.large hx
  filter_upwards [(A.smooth_weight i hx).continuousAt (lt_mem_nhds hi),
    eventually_all.mpr (fun j => A.compatible j hx)] with y hy hy'
  exact ⟨⟨i,hy⟩,hy'⟩

theorem difference {i k : Fin n} (hx : x ∈ S) (hi : 0 < A.ψ i x) (hk : 0 < A.ψ k x)
    {y : E3} (hy : A.Good x y) :
    A.sectionValue i y - A.sectionValue k y = c i k := by
  rw [sectionValue,sectionValue,← sub_div,div_eq_iff (A.mass_pos hy.1).ne',
    ← Finset.sum_sub_distrib,mul_comm,mass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  by_cases hj : A.weight j y = 0
  · rw [hj,zero_mul,zero_mul]
  have hv := hy.2 j hj
  exact congrArg (A.weight j y * ·) (by
    linarith [A.overlap x hx i k hi hk,A.overlap x hx i j hi hv,A.overlap x hx k j hk hv])


open scoped Classical

def phase (x : E3) : ℝ :=
  if h : A.active x then A.sectionValue h.choose x else 0

def differential (x : E3) : E3 →L[ℝ] ℝ :=
  if h : A.active x then fderiv ℝ (A.sectionValue h.choose) x else 0

theorem agrees {i : Fin n} (hx : x ∈ S) (hi : 0 < A.ψ i x) :
    ∀ᶠ y in 𝓝 x, (A.phase y : Circle) = (A.sectionValue i y : Circle) ∧
      fderiv ℝ (A.sectionValue i) y = A.differential y := by
  filter_upwards [(A.good hx).eventually_nhds] with y hy
  have ha := hy.self_of_nhds.1
  have hk := hy.self_of_nhds.2 _ ha.choose_spec.ne'
  rw [phase,differential,dite_eq_left ha,dite_eq_left ha]
  constructor
  · rw [← sub_eq_zero,← AddCircle.coe_sub,A.difference hx hk hi hy.self_of_nhds]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨c ha.choose i,by simp⟩
  have he : A.sectionValue i =ᶠ[𝓝 y] fun z => A.sectionValue ha.choose z + c i ha.choose := by
    filter_upwards [hy] with z hz
    linarith [A.difference hx hi hk hz]
  rw [he.fderiv_eq,fderiv_add_const]

theorem smooth_phase : Spin.SmoothPhase S A.phase A.differential := by
  intro x hx
  obtain ⟨i,hi⟩ := A.large hx
  exact ⟨A.sectionValue i,A.smooth_section i hx,A.agrees hx ((A.compatible i hx).self_of_nhds hi.ne')⟩


theorem jets {i : Fin n} (hr : S ⊆ closure (interior S)) (hx : x ∈ S) (hi : 0 < A.ψ i x) :
    A.differential x = fderiv ℝ (A.a i) x ∧
    fderiv ℝ A.differential x = fderiv ℝ (fderiv ℝ (A.a i)) x := by
  have : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp (hr hx)
  have he : ∀ᶠ y in 𝓝[interior S] x, A.sectionValue i =ᶠ[𝓝 y] A.a i := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((A.smooth i x hx).continuousAt (lt_mem_nhds hi))] with y hy hy'
    filter_upwards [isOpen_interior.mem_nhds hy,
      (A.smooth i _ (interior_subset hy)).continuousAt (lt_mem_nhds hy')] with z hz hz'
    exact A.value (interior_subset hz) hz'
  have hd : A.differential =ᶠ[𝓝 x] fderiv ℝ (A.sectionValue i) :=
    (A.agrees hx hi).mono fun _ hy => hy.2.symm
  have h₁ := (A.smooth_section i hx).fderiv_right (m := ∞) (by simp)
  have h₂ := (A.regular i x hx).fderiv_right (m := ∞) (by simp)
  rw [hd.eq_of_nhds,hd.fderiv_eq]
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[interior S] x) h₁.continuousAt.continuousWithinAt
    h₂.continuousAt.continuousWithinAt (he.mono fun _ hy => hy.fderiv_eq),?_⟩
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[interior S] x)
    (h₁.fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    (h₂.fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt ?_
  exact he.mono fun _ hy => (hy.fderiv (𝕜 := ℝ)).fderiv_eq

end Patches
end Cut.PhasePatch

end StationaryEnds.RiemannianAppendix
