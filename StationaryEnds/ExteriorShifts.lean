module

public import StationaryEnds.ProductLinks

/-!
# Coordinate and Euclidean one-forms on product ends

Equality on the coordinate basis extends to all tangent vectors by
bilinearity. No decay or gauge for the time section enters this step.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

def shiftOf (α : Form) : Shift := fun x => ∑ i, α (ofLpL x) i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)

theorem shift_comp (α : Form) : shiftComp (shiftOf α) = α := by
  ext x j
  simp [shiftComp, shiftOf, PiLp.single_apply, ofLpL_apply, eq_comm]

theorem shift_smooth {α : Form} {x : E3} (ha : ContDiffAt ℝ ∞ α (ofLpL x)) :
    ContDiffAt ℝ ∞ (shiftOf α) x := by
  unfold shiftOf
  exact ContDiffAt.sum fun i _ =>
    ((contDiffAt_pi.mp ha i).comp _ ofLpL.contDiff.contDiffAt).smul contDiffAt_const

theorem shiftComp_smooth {α : Shift} {x : Point} (ha : ContDiffAt ℝ ∞ α (WithLp.toLp 2 x)) :
    ContDiffAt ℝ ∞ (shiftComp α) x :=
  contDiffAt_pi.mpr fun _ =>
    (ha.comp x toLpL.contDiff.contDiffAt).clm_apply contDiffAt_const

theorem basis_ext {A B : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (h : ∀ i j, A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (u v : E3) :
    A u v = B u v := by
  have he (w : E3) : w = ∑ i, w i • EuclideanSpace.single i 1 := by
    ext i
    simp [Pi.single_apply]
  rw [he u, he v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, h]

def physical (P : Orbit) : Fields := ⟨P.γ, P.γi, P.V, P.W⟩

theorem twist_basis (P : Orbit) (x : Point) (i j : Fin 3) :
    P.twist (WithLp.toLp 2 x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (-1 : ℝ) * (physical P).twist x i j := by
  rw [Orbit.twist, paperTwist, WithLp.ofLp_toLp, matBil_single, neg_one_mul]
  rfl

theorem primitive_iff {P : Orbit} {α : Shift} {x : Point}
    (ha : DifferentiableAt ℝ α (WithLp.toLp 2 x)) :
    (∀ i j, curl (shiftComp α) x i j = (-1 : ℝ) * (physical P).twist x i j) ↔
      (∀ u v, fderiv ℝ α (WithLp.toLp 2 x) u v - fderiv ℝ α (WithLp.toLp 2 x) v u =
        P.twist (WithLp.toLp 2 x) u v) := by
  simp only [curl, pd_shiftComp ha, ← twist_basis]
  constructor
  · intro h
    exact basis_ext (A := fderiv ℝ α (WithLp.toLp 2 x) - (fderiv ℝ α (WithLp.toLp 2 x)).flip)
      (B := P.twist (WithLp.toLp 2 x)) h
  · exact fun h _ _ => h _ _

theorem beyond_iff {P : Point → Prop} :
    (∀ᶠ x in beyond, P x) ↔ ∃ R > 0, ∀ x, R < eucR x → P x := Marked.eventually_iff

theorem beyond_stable : Stable beyond := by
  intro P h
  rw [beyond_iff] at h ⊢
  obtain ⟨R, hp, hh⟩ := h
  refine ⟨R, hp, fun x hx => ?_⟩
  exact (continuous_eucR.continuousAt.eventually (lt_mem_nhds hx)).mono hh

theorem primitive_beyond (A : Representative) :
    ∀ᶠ x in beyond, (physical A.orbit).Primitive (-1) (shiftComp A.α) x := by
  refine beyond_iff.mpr ⟨A.R, A.pos, fun x hx => ?_⟩
  have hh := toLp_mem_exterior hx
  have hs := A.smooth.contDiffAt ((isOpen_exterior A.R).mem_nhds hh)
  exact ⟨shiftComp_smooth hs, (primitive_iff (hs.differentiableAt (by simp))).mpr
    (A.primitive _ hh)⟩

theorem representative (P : Orbit) {α : Form}
    (ha : ∀ᶠ x in beyond, (physical P).Primitive (-1) α x) :
    ∃ A : Representative, A.orbit = P ∧ shiftComp A.α = α := by
  obtain ⟨R, hp, hh⟩ := beyond_iff.mp ha
  have ht (y : E3) (hy : y ∈ exterior R) : (physical P).Primitive (-1) α (ofLpL y) := by
    apply hh
    rw [ofLpL_apply, ← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
    exact hy
  have hs (y : E3) (hy : y ∈ exterior R) := shift_smooth (ht y hy).1
  have he (y : E3) (hy : y ∈ exterior R) :
      ∀ u v, fderiv ℝ (shiftOf α) y u v - fderiv ℝ (shiftOf α) y v u = P.twist y u v := by
    have hd : DifferentiableAt ℝ (shiftOf α) (WithLp.toLp 2 (ofLpL y)) :=
      (hs y hy).differentiableAt (by simp)
    apply (primitive_iff (P := P) hd).mp
    rw [shift_comp]
    exact (ht y hy).2
  exact ⟨⟨P, shiftOf α, R, hp, fun y hy => (hs y hy).contDiffWithinAt, he⟩, rfl, shift_comp α⟩

end

end StationaryEnds.Punctured
