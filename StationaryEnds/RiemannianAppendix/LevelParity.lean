module

public import StationaryEnds.RiemannianAppendix.TorusIntersection
public import StationaryEnds.RiemannianAppendix.SurfaceCost

/-!
# Curvature and parity of a regular level

A level circle is either primitive or bounds a disk. The disk alternative
already costs a full Gauss–Bonnet unit on that torus. Otherwise all the
disjoint circles on a given torus have the same nonzero mod-two class.
The selected restriction then gives an odd total number of boundary
components and a full curvature cost on the level.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Real


namespace Cut

theorem TorusCurve.primitive_nonzero (α : TorusCurve) (h : IsCoprime α.a α.b) :
    α.dual ≠ 0 := by
  intro hz
  have ha : (α.a : ZMod 2) = 0 := congrFun hz 1
  have hb : (α.b : ZMod 2) = 0 := congrFun hz 0
  obtain ⟨x,y,he⟩ := h
  have h' := congrArg (fun n : ℤ => (n:ZMod 2)) he
  simp [ha,hb] at h'

variable {P : Type*} [MetricSpace P] {b : ℕ} {T : Fin b → TorusParameter P}
variable {f : C(P,Circle)} {t D q : ℝ}

/-- A differential lower bound on the level, in the piece and on all
boundary tori. The tangential functions use the torus coordinates. -/
structure RegularAt (T : Fin b → TorusParameter P) (f : C(P,Circle)) (t q : ℝ)
    (Q : P → ℝ) (B : Fin b → Plane → ℝ) : Prop where
  interior : ∀ p, f p = (t : Circle) → q ≤ Q p
  boundary : ∀ i z, f ((T i).φ z) = (t : Circle) → q ≤ B i z

/-- The comparison coefficient for both curvature terms, obtained
from the Hessian bound divided by the differential lower bound. -/
def levelCost (D q : ℝ) := D + D/q + (D/q)^2

theorem levelCost_nonneg (hD : 0 ≤ D) (hq : 0 < q) : 0 ≤ levelCost D q := by
  unfold levelCost
  positivity

/-- The regular level with its two curvature estimates, actual level
circles in torus coordinates and their integral classification. The
sum of the oriented boundary classes modulo two is the Poincaré dual
of the restriction. The disk and surface costs will both be derived. -/
structure Level (T : Fin b → TorusParameter P) (f : C(P,Circle)) (t D : ℝ)
    (Q : P → ℝ) (B : Fin b → Plane → ℝ) where
  F : Surface
  ι : F.S → P
  image : range ι = {p | f p = (t : Circle)}
  shape : F.S → ℝ
  hessian : ∀ x, |shape x| * Q (ι x) ≤ D
  gauss : ∀ x, |F.K x| ≤ D + |shape x|^2
  n : Fin b → ℕ
  curve : ∀ i, Fin (n i) → TorusCurve
  count : F.circles = ∑ i, n i
  simple : ∀ i j, InjOn ((curve i j).pt (T i)) (Ico 0 1)
  disjoint : ∀ i j k, j ≠ k → Disjoint ((curve i j).trace (T i)) ((curve i k).trace (T i))
  trace : ∀ i, ⋃ j, (curve i j).trace (T i) = {p | p ∈ range (T i).φ ∧ f p = (t : Circle)}
  dual : ∀ i, ∑ j, (curve i j).dual = (T i).restriction f
  edge : ∀ x, ∃ i z, f ((T i).φ z) = (t : Circle) ∧
    ∃ J : ℝ, |J| * B i z ≤ D ∧ |F.k x| ≤ D + |J|
  classify : ∀ i j, IsCoprime (curve i j).a (curve i j).b ∨
    ∃ A : Surface, A.circles = 1 ∧ A.area.real univ ≤ (T i).area ∧
      A.length.real univ ≤ F.length.real univ ∧ (∀ x, |A.K x| ≤ D) ∧
      ∀ y, ∃ z, f ((T i).φ z) = (t : Circle) ∧ |A.k y| * B i z ≤ D

namespace Level

variable {Q : P → ℝ} {B : Fin b → Plane → ℝ} (L : Level T f t D Q B)
variable (hD : 0 ≤ D) (hq : 0 < q) (hr : RegularAt T f t q Q B)

theorem count_odd (i : Fin b) (h : ∀ j, (L.curve i j).dual ≠ 0) :
    Odd (L.n i) ↔ (T i).restriction f ≠ 0 := by
  rw [← L.dual]
  by_cases hn : L.n i = 0
  · have hi : IsEmpty (Fin (L.n i)) := by rw [hn]; infer_instance
    simp [hn]
  let j : Fin (L.n i) := ⟨0,Nat.pos_of_ne_zero hn⟩
  have he (k : Fin (L.n i)) : (L.curve i k).dual = (L.curve i j).dual := by
    by_cases hk : k = j
    · rw [hk]
    exact ((cup2_isotropic_pair _ _ ((L.curve i k).disjoint_cup _ _ (L.disjoint i k j hk))).resolve_left
      (h k)).resolve_left (h j)
  have hs : (∑ k, (L.curve i k).dual) = (L.n i : ZMod 2) • (L.curve i j).dual := by
    simp_rw [he]
    simp [Nat.cast_smul_eq_nsmul]
  rw [hs,Ne,smul_eq_zero,or_iff_left (h j),ZMod.natCast_eq_zero_iff_even,Nat.not_even_iff_odd]

theorem total_odd {m : Fin b} (hm : (T m).restriction f ≠ 0)
    (hm' : ∀ i ≠ m, (T i).restriction f = 0) (h : ∀ i j, (L.curve i j).dual ≠ 0) :
    Odd L.F.circles := by
  rw [L.count,Finset.odd_sum_iff_odd_card_odd]
  have he : Finset.univ.filter (fun i => Odd (L.n i)) = {m} := by
    ext i
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ i),Finset.mem_singleton,L.count_odd i (h i)]
    exact ⟨fun hi => Classical.byContradiction fun hn => hi (hm' i hn),fun e => e.symm ▸ hm⟩
  rw [he,Finset.card_singleton]
  exact odd_one

include hD hq hr

theorem curvature :
    (∀ x, |L.F.K x| ≤ levelCost D q) ∧ (∀ y, |L.F.k y| ≤ levelCost D q) := by
  constructor
  · intro x
    have he : f (L.ι x) = (t : Circle) := by
      change L.ι x ∈ {p | f p = (t : Circle)}
      rw [← L.image]
      exact mem_range_self _
    have h₁ : |L.shape x| ≤ D/q := (le_div_iff₀ hq).mpr
      ((mul_le_mul_of_nonneg_left (hr.interior _ he) (abs_nonneg _)).trans (L.hessian x))
    unfold levelCost
    linarith [L.gauss x,pow_le_pow_left₀ (abs_nonneg _) h₁ 2,div_nonneg hD hq.le]
  · intro y
    obtain ⟨i,z,hz,J,hJ,hk⟩ := L.edge y
    have h₁ : |J| ≤ D/q := (le_div_iff₀ hq).mpr
      ((mul_le_mul_of_nonneg_left (hr.boundary _ _ hz) (abs_nonneg _)).trans hJ)
    unfold levelCost
    linarith [sq_nonneg (D/q)]

theorem cost {m : Fin b} (hm : (T m).restriction f ≠ 0)
    (hm' : ∀ i ≠ m, (T i).restriction f = 0)
    (hs : ∀ i, levelCost D q * (T i).area ≤ π) :
    π ≤ levelCost D q * (L.F.area.real univ + L.F.length.real univ) := by
  by_cases h : ∀ i j, (L.curve i j).dual ≠ 0
  · obtain ⟨hK,hk⟩ := L.curvature hD hq hr
    exact (by linarith [pi_pos] : π ≤ 2*π).trans (L.F.area_cost (L.total_odd hm hm' h) hK hk)
  push Not at h
  obtain ⟨i,j,hj⟩ := h
  obtain ⟨A,hA,ha,hl,hK,hk⟩ := (L.classify i j).resolve_left
    (fun hp => (L.curve i j).primitive_nonzero hp hj)
  have h₁ : ∀ x, |A.K x| ≤ levelCost D q := fun x => by
    unfold levelCost
    linarith [hK x,div_nonneg hD hq.le,sq_nonneg (D/q)]
  have h₂ : ∀ y, |A.k y| ≤ levelCost D q := by
    intro y
    obtain ⟨z,hz,hy⟩ := hk y
    have h₃ : |A.k y| ≤ D/q := (le_div_iff₀ hq).mpr
      ((mul_le_mul_of_nonneg_left (hr.boundary _ _ hz) (abs_nonneg _)).trans hy)
    unfold levelCost
    linarith [sq_nonneg (D/q)]
  have h₃ := A.area_cost (by rw [hA]; exact odd_one) h₁ h₂
  have hn := levelCost_nonneg hD hq
  linarith [mul_le_mul_of_nonneg_left (add_le_add ha hl) hn,hs i,
    mul_nonneg hn (measureReal_nonneg (μ := L.F.area) (s := univ))]

end Level

end Cut

end StationaryEnds.RiemannianAppendix
