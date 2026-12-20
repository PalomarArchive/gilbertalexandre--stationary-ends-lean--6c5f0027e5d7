module

public import StationaryEnds.Completion.FrameVariation
public import StationaryEnds.Completion.FrameSectors

/-! # Parallel frames on two angular sectors

Transport out the first ray and then along the chord to the second
ray. On either sector use chords based at its own ray. The two frames
coincide along the second ray, where the second chord is constant.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {g : R3 → SpatialForm} {Γ : R3 → Acceleration}

private theorem lower_bound {a b : R3} {r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r)
    (h : -(9/10:ℝ)*r^2 ≤ ⟪a,b⟫) (t : RayTime) :
    (1/8:ℝ) * r ≤ ‖a + (t:ℝ) • (b-a)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ht := t.2.1
  have hs := sub_nonneg.mpr t.2.2
  rw [show a + (t:ℝ) • (b-a) = (1-(t:ℝ)) • a + (t:ℝ) • b by module,
    norm_add_sq_real,norm_smul,norm_smul,ha,hb,
    Real.norm_of_nonneg hs,Real.norm_of_nonneg ht,
    real_inner_smul_left,real_inner_smul_right]
  have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hs ht)
  nlinarith [sq_nonneg (((t:ℝ)-1/2)*r),sq_nonneg r]

theorem chord_orthogonal : Chord cartesian (pole (ev 0)) (pole (ev 1)) := by
  refine ⟨pole_endpoint _,pole_endpoint _,Eventually.of_forall fun x t => ?_⟩
  rw [path_apply]
  apply lower_bound (pole_norm (norm_ev _) _) (pole_norm (norm_ev _) _) _ t
  rw [pole,pole,real_inner_smul_left,real_inner_smul_right,inner_ev_right]
  simp [ev]

theorem chord_sector (i : Fin 3) :
    Chord (cartesian.onOpen (sector_open (ev i))) (pole (ev i)) id := by
  have hid : Endpoint cartesian id := ⟨Eventually.of_forall fun _ => contDiffAt_id,
    Estimate.cartesian_id⟩
  refine ⟨(pole_endpoint _).onOpen _,hid.onOpen _,?_⟩
  apply eventually_inf_principal.mpr
  filter_upwards with x
  intro hx t
  rw [path_apply,id_eq]
  apply lower_bound (pole_norm (norm_ev _) _) rfl _ t
  rw [pole,real_inner_smul_left,real_inner_comm]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (show -(9/10:ℝ) * ‖x‖ ≤ ⟪x,ev i⟫ from
      (show -(9/10:ℝ) * ‖x‖ < ⟪x,ev i⟫ from hx).le) (norm_nonneg _))

/-- The two sectors are anchored by parallel transport from the same
point of the first ray. This forces agreement on the second ray. -/
theorem Geometry.sectors (h : Geometry g Γ) :
    ∃ F G, Transported (cartesian.onOpen (sector_open (ev 0))) g Γ id F ∧
      Transported (cartesian.onOpen (sector_open (ev 1))) g Γ id G ∧
      ∀ᶠ r : ℝ in atTop, F (r • ev 1) = G (r • ev 1) := by
  obtain ⟨U,hU⟩ := h.ray (norm_ev 0)
  have hV := chord_orthogonal.advance_transported h hU
  have hF := (chord_sector 0).advance_transported h (hU.onOpen _)
  have hG := (chord_sector 1).advance_transported h (hV.onOpen _)
  refine ⟨_,_,hF,hG,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have he : id (r • ev 1) = pole (ev 1) (r • ev 1) := by
    rw [id_eq,pole,norm_smul,norm_ev,mul_one,Real.norm_of_nonneg hr]
  rw [advance_stationary h _ he]
  exact advance_at_endpoint h _ _ he

end StationaryEnds.Completion.Frame
