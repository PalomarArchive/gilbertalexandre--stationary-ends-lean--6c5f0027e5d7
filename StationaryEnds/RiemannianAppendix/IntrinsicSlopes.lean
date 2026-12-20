module

public import StationaryEnds.RiemannianAppendix.BoundaryCarry

/-!
# The rejoining calculation in arbitrary slope coordinates

Keep the homology frames fixed while selecting short representatives.
The boundary skew pairing, evaluated against a difference of two
carried classes, gives equality of their transverse coefficients.
No basis adapted to a previously chosen line is required.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

def pair (v w : Slope) := v.1 * w.2 - v.2 * w.1

theorem multiple {v w : Slope} (hv : v ≠ 0) (h : pair v w = 0) : ∃ t : ℚ, w = t • v := by
  unfold pair at h
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun he => hv (Prod.ext h₁ he)
    refine ⟨w.2 / v.2,?_⟩
    rw [h₁,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_iff_right h₂] at h
    ext <;> simp [h₁,h,h₂]
  refine ⟨w.1 / v.1,?_⟩
  ext
  · simp [h₁]
  · change w.2 = w.1 / v.1 * v.2
    field_simp
    linarith

theorem pair_smul (a b : ℚ) (v : Slope) : pair (a • v) (b • v) = 0 := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

namespace Torus

variable {A : Torus} {c : ℝ} {v w : Slope}

/-- An actual representative in the indicated class. -/
def Rep (A : Torus) (c : ℝ) (v : Slope) : Prop :=
  ∃ γ : RectLoop A.T, A.cls γ = v ∧ γ.length ≤ c

theorem Rep.short (h : A.Rep c v) : A.Short c v := by
  obtain ⟨γ,hγ,hl⟩ := h
  exact ⟨γ,1,one_ne_zero,by rwa [one_smul],hl⟩

theorem pair_of_disjoint {α β : RectLoop A.T} (h : Disjoint α.trace β.trace) :
    pair (A.cls α) (A.cls β) = 0 := sub_eq_zero.mpr (A.intersection α β h)

theorem shared (hall : A.Through c) (hv : A.Rep c v) (hw : A.Rep c w)
    (hd : 4*c < A.diam) : pair v w = 0 := by
  obtain ⟨α,rfl,hα⟩ := hv
  obtain ⟨β,rfl,hβ⟩ := hw
  by_contra h
  obtain ⟨p,hp,hp'⟩ := Set.not_disjoint_iff.mp (fun he => h (pair_of_disjoint he))
  have near (x : A.T) : dist x p ≤ 2*c := by
    obtain ⟨γ,hx,hγ,hl⟩ := hall x
    by_cases h₁ : Disjoint γ.trace α.trace
    · have h₂ : ¬ Disjoint γ.trace β.trace := by
        intro he
        obtain ⟨a,ha⟩ := multiple hγ (pair_of_disjoint h₁)
        obtain ⟨b,hb⟩ := multiple hγ (pair_of_disjoint he)
        exact h (by rw [ha,hb,pair_smul])
      obtain ⟨q,hq,hq'⟩ := Set.not_disjoint_iff.mp h₂
      linarith [dist_triangle x q p,γ.dist_le hx hq,β.dist_le hq' hp']
    obtain ⟨q,hq,hq'⟩ := Set.not_disjoint_iff.mp h₁
    linarith [dist_triangle x q p,γ.dist_le hx hq,α.dist_le hq' hp]
  apply hd.not_ge
  apply Metric.diam_le_of_forall_dist_le (by linarith [α.length_nonneg])
  intro x _ y _
  linarith [dist_triangle_right x y p,near x,near y]

/-- An isometric identification of one cut seen from adjacent pieces
and its induced map on rational homology. -/
structure Identification (A B : Torus) (F : Slope ≃ₗ[ℚ] Slope) where
  e : A.T ≃ᵢ B.T
  homology : ∀ γ : RectLoop A.T,
    B.cls (γ.post e.isometry.lipschitzWith.lipschitzOnWith (subset_univ _)) = F (A.cls γ)

theorem Identification.rep {B : Torus} {F : Slope ≃ₗ[ℚ] Slope}
    (e : Identification A B F) (h : A.Rep c v) : B.Rep c (F v) := by
  obtain ⟨γ,rfl,hl⟩ := h
  refine ⟨_,e.homology γ,?_⟩
  exact (γ.post_length e.e.isometry.lipschitzWith.lipschitzOnWith (subset_univ _)).trans
    (by simpa using hl)

end Torus

variable {K c : ℝ} {Y : Piece}

/-- The short class that was selected independently on each boundary.
All representatives map to the same nonzero class in the piece. -/
structure Carried (G : Body Y K) (c : ℝ) where
  h : Fin Y.n → ℚ
  nonzero : h ≠ 0
  v : Fin Y.n → Slope
  common : ∀ i, Y.π (Pi.single i (v i)) = h
  through : ∀ i, (G.torus i).Through c
  rep : ∀ i, (G.torus i).Rep c (v i)

theorem Body.Carries.select {G : Body Y K} (h : G.Carries c) : Nonempty (Carried G c) := by
  obtain ⟨v,hv,h⟩ := h
  let q := fun i => Classical.choice (G.torus_nonempty i)
  choose γ _ hl he using fun i => h i (q i)
  refine ⟨v,hv,fun i => (G.torus i).cls (γ i),he,?_,fun i => ⟨γ i,rfl,hl i⟩⟩
  intro i x
  obtain ⟨α,ha,hs,he'⟩ := h i x
  refine ⟨α,⟨0,left_mem_Icc.mpr zero_le_one,ha⟩,?_,hs⟩
  intro hh
  rw [hh,Pi.single_zero,map_zero] at he'
  exact hv he'.symm

namespace Carried

variable {G : Body Y K} (C : Carried G c)

theorem ne (i : Fin Y.n) : C.v i ≠ 0 := by
  intro he
  have h := C.common i
  rw [he,Pi.single_zero,map_zero] at h
  exact C.nonzero h.symm

theorem paired_single (i : Fin Y.n) (w : Fin Y.n → Slope) :
    bdryForm (Pi.single i (C.v i)) w = pair (C.v i) (w i) := by
  rw [bdryForm,Finset.sum_eq_single i]
  · simp [pair]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem same {w : Fin Y.n → Slope} (hw : Y.π w = 0) (i j : Fin Y.n) :
    pair (C.v i) (w i) = pair (C.v j) (w j) := by
  have hk : Pi.single i (C.v i) - Pi.single j (C.v j) ∈ LinearMap.ker Y.π := by
    rw [LinearMap.mem_ker,map_sub,C.common,C.common,sub_self]
  have h := Y.isotropic _ hk w (LinearMap.mem_ker.mpr hw)
  have he : ∀ a b : Fin Y.n → Slope, bdryForm (a-b) w = bdryForm a w - bdryForm b w := by
    intro a b
    rw [bdryForm,bdryForm,bdryForm,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]; ring)
  rwa [he,C.paired_single,C.paired_single,sub_eq_zero] at h

theorem attached {w : Fin Y.n → Slope} (hw : Y.π w = 0) (i : Fin Y.n)
    (hi : pair (C.v i) (w i) = 0)
    (ha : ∀ j ≠ i, ∃ m : Slope →ₗ[ℚ] ℚ, m (C.v j) ≠ 0 ∧ m (w j) = 0) : w i = 0 := by
  obtain ⟨t,ht⟩ := multiple (C.ne i) hi
  have he : w = t • Pi.single i (C.v i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [ht]
    obtain ⟨m,hm,hz⟩ := ha j hj
    obtain ⟨a,h⟩ := multiple (C.ne j) ((C.same hw j i).trans hi)
    rw [h,map_smul,smul_eq_mul,mul_eq_zero,or_iff_left hm] at hz
    simp [h,hz,Pi.single_eq_of_ne hj]
  rw [he,map_smul,C.common,smul_eq_zero,or_iff_left C.nonzero] at hw
  rw [ht,hw,zero_smul]

theorem trunk {w : Fin Y.n → Slope} (hw : Y.π w = 0) (i o : Fin Y.n)
    (ho : w o = 0)
    (ha : ∀ j, j ≠ i → j ≠ o → ∃ m : Slope →ₗ[ℚ] ℚ, m (C.v j) ≠ 0 ∧ m (w j) = 0) :
    w i = 0 := by
  have hi : pair (C.v i) (w i) = 0 := by rw [C.same hw i o,ho]; simp [pair]
  refine C.attached hw i hi (fun j hj => ?_)
  by_cases hjo : j = o
  · subst j
    rw [ho]
    by_cases h₁ : (C.v o).1 = 0
    · exact ⟨LinearMap.snd ℚ ℚ ℚ,fun h₂ => C.ne o (Prod.ext h₁ h₂),map_zero _⟩
    · exact ⟨LinearMap.fst ℚ ℚ ℚ,h₁,map_zero _⟩
  exact ha j hj hjo


end Carried

end Cut

end StationaryEnds.RiemannianAppendix
