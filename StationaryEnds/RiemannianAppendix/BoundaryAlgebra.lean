module

public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport

/-!
# The boundary calculation with arbitrary attached compact sides

Step 4 of Theorem 16 uses only isotropy of the kernel and a common
nonzero carried class. Under these hypotheses, a relation with one
vanishing transverse coefficient has all transverse coefficients zero.
This gives survival after any finite collection of substitutions and
injectivity at each end when two boundaries remain.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set


namespace Cut

/-- Rational boundary homology in an intersection basis. -/
abbrev Slope := ℚ × ℚ

/-- The short direction of the chosen basis. -/
def horizontal : Slope := (1,0)

theorem horizontal_ne : horizontal ≠ 0 := by simp [horizontal]

/-- Inclusion from all the boundary tori of one piece in the homology
basis supplied by Mayer--Vietoris. `n` is the number of boundary tori.
The isotropy assertion is the vanishing of the boundary intersection
form on bounding cycles. -/
structure Piece where
  n : ℕ
  π : (Fin n → Slope) →ₗ[ℚ] (Fin n → ℚ)
  isotropic : ∀ v ∈ LinearMap.ker π, ∀ w ∈ LinearMap.ker π, bdryForm v w = 0

namespace Piece

/-- A nonzero rational class represented in the short direction of every
boundary torus, after rescaling the basis of each torus. -/
def Carries (P : Piece) : Prop := ∃ h, h ≠ 0 ∧ ∀ i, P.π (hCls i) = h

variable {P : Piece}

theorem Carries.same_transverse (hc : P.Carries)
    {w : Fin P.n → Slope} (hw : P.π w = 0) (i j : Fin P.n) : (w i).2 = (w j).2 := by
  obtain ⟨h,_,hπ⟩ := hc
  have hk : hCls i - hCls j ∈ LinearMap.ker P.π := by
    rw [LinearMap.mem_ker,map_sub,hπ,hπ,sub_self]
  have h0 := P.isotropic _ hk w (LinearMap.mem_ker.mpr hw)
  have hlin : ∀ a b : Fin P.n → Slope, bdryForm (a-b) w = bdryForm a w - bdryForm b w := by
    intro a b
    rw [bdryForm,bdryForm,bdryForm,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  rwa [hlin,bdryForm_hCls,bdryForm_hCls,sub_eq_zero] at h0

/-- A one-dimensional compact side is described by the map induced from
the torus. If the first generator survives, its kernel contains no
nonzero horizontal vector. -/
theorem kill_horizontal (m : Slope →ₗ[ℚ] ℚ) (hm : m horizontal ≠ 0)
    {v : Slope} (hv : m v = 0) (ht : v.2 = 0) : v = 0 := by
  have he : v = v.1 • horizontal := by ext <;> simp [horizontal,ht]
  rw [he,map_smul,smul_eq_mul,mul_eq_zero,or_iff_left hm] at hv
  rw [he,hv,zero_smul]

/-- If a bounding relation is supported at most at `i` and has no
transverse coefficient there, the coefficient at `i` vanishes too. -/
theorem Carries.isolated (hc : P.Carries) {w : Fin P.n → Slope} (hw : P.π w = 0)
    (i : Fin P.n) (ht : (w i).2 = 0) (hrest : ∀ j, j ≠ i → w j = 0) : w i = 0 := by
  obtain ⟨h,hh,hπ⟩ := hc
  have he : w = (w i).1 • hCls i := by
    funext j
    by_cases hj : j = i
    · subst j
      ext <;> simp [hCls,ht]
    · simp [hrest j hj,hCls,Pi.single_eq_of_ne hj]
  have hzero : (w i).1 = 0 := by
    rw [he,map_smul,hπ,smul_eq_zero,or_iff_left hh] at hw
    exact hw
  exact Prod.ext hzero ht

/-- After filling all other boundaries, the incoming short class
survives. The attached slopes may be different at every boundary. -/
theorem Carries.attached (hc : P.Carries) {w : Fin P.n → Slope} (hw : P.π w = 0)
    (i : Fin P.n) (ht : (w i).2 = 0)
    (hbound : ∀ j, j ≠ i → ∃ m : Slope →ₗ[ℚ] ℚ, m horizontal ≠ 0 ∧ m (w j) = 0) :
    w i = 0 := by
  refine hc.isolated hw i ht ?_
  intro j hj
  obtain ⟨m,hm,hzero⟩ := hbound j hj
  exact kill_horizontal m hm hzero ((hc.same_transverse hw j i).trans ht)

/-- On the trunk the second unfilled boundary kills the transverse
coefficient of a relation supported only at the first boundary. Thus an
arbitrary incoming class survives, without matching slopes between
consecutive trunk pieces. -/
theorem Carries.trunk (hc : P.Carries) {w : Fin P.n → Slope} (hw : P.π w = 0)
    (i o : Fin P.n) (hne : i ≠ o) (ho : w o = 0)
    (hbound : ∀ j, j ≠ i → j ≠ o →
      ∃ m : Slope →ₗ[ℚ] ℚ, m horizontal ≠ 0 ∧ m (w j) = 0) : w i = 0 := by
  have ht : (w i).2 = 0 := by rw [hc.same_transverse hw i o,ho]; rfl
  refine hc.isolated hw i ht ?_
  intro j hj
  rcases eq_or_ne j o with rfl | hjo
  · exact ho
  · obtain ⟨m,hm,hzero⟩ := hbound j hj hjo
    exact kill_horizontal m hm hzero ((hc.same_transverse hw j i).trans ht)

/-- The boundary map for the product of a circle with a punctured sphere.
One coordinate records the fiber sum, and the remaining coordinates
record differences of transverse coefficients. -/
def fiberMap {n : ℕ} (i : Fin n) : (Fin n → Slope) →ₗ[ℚ] (Fin n → ℚ) where
  toFun w j := if j = i then ∑ k, (w k).1 else (w j).2 - (w i).2
  map_add' v w := by
    ext j
    by_cases h : j = i <;> simp [h,Finset.sum_add_distrib]
    ring
  map_smul' a w := by
    ext j
    by_cases h : j = i <;> simp [h,Finset.mul_sum,mul_sub]

theorem fiberMap_kernel {n : ℕ} {i : Fin n} {w : Fin n → Slope}
    (hw : w ∈ LinearMap.ker (fiberMap i)) :
    (∑ k, (w k).1) = 0 ∧ ∀ j, (w j).2 = (w i).2 := by
  rw [LinearMap.mem_ker] at hw
  constructor
  · simpa [fiberMap] using congrFun hw i
  · intro j
    by_cases hj : j = i
    · rw [hj]
    · simpa [fiberMap,hj,sub_eq_zero] using congrFun hw j

def fibered {n : ℕ} (i : Fin n) : Piece where
  n := n
  π := fiberMap i
  isotropic v hv w hw := by
    obtain ⟨hv₁,hv₂⟩ := fiberMap_kernel hv
    obtain ⟨hw₁,hw₂⟩ := fiberMap_kernel hw
    unfold bdryForm
    simp only [hv₂,hw₂,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hv₁,hw₁,
      zero_mul,mul_zero,sub_zero]

theorem fibered_carries {n : ℕ} (i : Fin n) : (fibered i).Carries := by
  change ∃ h : Fin n → ℚ, h ≠ 0 ∧ ∀ j, fiberMap i (hCls j) = h
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro he
    simpa using congrFun he i
  · intro j
    ext k
    by_cases hk : k = i <;>
      simp [fiberMap,hCls,Pi.single_apply,hk,apply_ite Prod.fst,apply_ite Prod.snd]

end Piece

end Cut

end StationaryEnds.RiemannianAppendix
