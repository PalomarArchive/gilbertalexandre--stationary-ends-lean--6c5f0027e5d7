module

public import StationaryEnds.RiemannianAppendix.BoundarySplitting
public import StationaryEnds.RiemannianAppendix.BoundaryPeriods

/-!
# Integral boundary generation without a Betti-number assumption

On each torus a nonzero exterior period row determines a primitive
direction. Use Bézout to pick a complementary row and split it
across the torus. Exterior Stokes makes the interior restrictions
dual to the chosen primitive directions. This constructs the full
integral spanning matrix and its rational Lagrangian kernel.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes

theorem primitive_direction (p : Row) (h : p ≠ 0) :
    ∃ u w : Row, det₂ u w = 1 ∧ ∀ a, det₂ a p = 0 → det₂ a w = 0 := by
  let d : ℤ := Int.gcd p.1 p.2
  have hd : d ≠ 0 := by
    intro he
    have hh := Int.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp he)
    exact h (Prod.ext hh.1 hh.2)
  obtain ⟨b,hb⟩ := Int.gcd_dvd_left p.1 p.2
  obtain ⟨c,hc⟩ := Int.gcd_dvd_right p.1 p.2
  change p.1 = d*b at hb
  change p.2 = d*c at hc
  refine ⟨(Int.gcdB p.1 p.2,-Int.gcdA p.1 p.2),(b,c),?_,?_⟩
  · apply mul_left_cancel₀ hd
    have he : d = p.1 * Int.gcdA p.1 p.2 + p.2 * Int.gcdB p.1 p.2 :=
      Int.gcd_eq_gcd_ab _ _
    dsimp only [det₂]
    linear_combination -he - (Int.gcdA p.1 p.2) * hb - (Int.gcdB p.1 p.2) * hc
  intro a ha
  apply mul_left_cancel₀ hd
  unfold det₂ at ha
  rw [hb,hc] at ha
  dsimp only [det₂]
  linear_combination ha

namespace Region

variable {n : ℕ} (R : Region n)

theorem directions (i : Fin n) :
    ∃ u w : Row, det₂ u w = 1 ∧ ∀ g, R.Outside g → ∀ a, (R.T i).Indices g a → det₂ a w = 0 := by
  obtain ⟨f,hf,p,hp,h⟩ := R.exterior_nonzero i
  obtain ⟨u,w,he,hh⟩ := primitive_direction p h
  exact ⟨u,w,he,fun g hg a ha => hh a (R.exterior_relation i hg hf ha hp)⟩

/-- Each chosen angular pair gives one globally defined phase on
the inner open set. Its winding row pairs integrally with every
selected exterior direction. -/
theorem generators :
    ∃ (f : Fin n → E3 → Circle) (p : Fin n → Fin n → Row) (w : Fin n → Row),
      (∀ j, R.Inside (f j)) ∧ (∀ j i, (R.T i).Indices (f j) (p j i)) ∧
      (∀ i j, det₂ (p j i) (w i) = if i = j then 1 else 0) ∧
      (∀ j k, ∑ i, det₂ (p j i) (p k i) = 0) := by
  choose u w hu hw using R.directions
  choose f g hf hg p q hp hq h using fun i => R.split_pair i (u i)
  refine ⟨f,p,w,hf,hp,?_,fun j k => R.relation (hf j) (hf k) (hp j) (hp k)⟩
  intro i j
  have hz := hw i _ (hg j) _ (hq j i)
  have hh : det₂ (p j i) (w i) = det₂ (p j i - q j i) (w i) := by
    simp only [det₂,Prod.fst_sub,Prod.snd_sub] at hz ⊢
    linear_combination hz
  rw [hh,h]
  split
  · subst j
    exact hu _
  simp [det₂]

variable {P : Type*} [MetricSpace P]
variable (T : Fin n → TorusParameter P) (e : P → E3)

/-- Periods for the original parameterized boundary of the piece.
The embedding is needed here only to identify the given parameters
with the central sections of the physical torus collars. -/
theorem periods (he : Continuous e) (hi : ∀ x, e x ∈ R.K)
    (hc : ∀ i z, e ((T i).φ z) = (R.T i).slice 0 z) :
    ∃ H : Periods P n, H.Spans T ∧ H.Stokes T := by
  obtain ⟨f,p,w,hf,hp,hw,hs⟩ := R.generators
  have hh (j : Fin n) : Continuous (f j ∘ e) := continuous_iff_continuousAt.mpr fun x =>
    (hf j _ ((R.depth_sign.mpr (hi x)).trans_lt (by norm_num))).continuousAt.comp
      (he.continuousAt (x := x))
  let H : Periods P n := fun j => ⟨_,hh j⟩
  have he' (j i : Fin n) : p j i = (winding (H j) (T i).meridian,
      winding (H j) (T i).longitude) := by
    apply (hp j i).read
    intro z
    exact congrArg (f j) (hc i z)
  refine ⟨H,?_,?_⟩
  · intro i
    let v : Fin 2 → ℤ := ![(w i).2,-(w i).1]
    refine ⟨fun a => if a.1 = i then v a.2 else 0,fun j => ?_⟩
    rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · have heq := hw i j
      rw [he' j i] at heq
      rw [← heq]
      simp [TorusParameter.generators,v,Fin.sum_univ_two,det₂]
      ring
    · intro k _ hk
      simp [hk]
    simp
  intro j k
  have h := hs j k
  simp only [he',det₂] at h
  simp only [Periods.mer,Periods.lon,Periods.cls]
  exact_mod_cast h

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
