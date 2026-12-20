module

public import StationaryEnds.CenteredOrigin

/-!
# Orientation of a product isometry at the compact point

Once the stationary vector is fixed, the determinant of the full
Jacobian equals that of the projected map. On a full product tail its
sign is therefore the sign of the limiting orthogonal frame.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Full4D

variable {A B : Compact} {Φ Ψ : Transform} {O : Eikonal.Mat} {ε : ℝ}

def frame (Φ : Transform) : Eikonal.Mat := jacMat (pointed Φ) 0

theorem frame_identity (hd : HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) 0) :
    frame Φ = 1 := by
  ext i j
  rw [frame, jacMat_apply_eq hd.differentiableAt, hd.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

theorem frame_derivative (he : DifferentiableAt ℝ (pointed Φ) 0) (hf : frame Φ = 1) :
    HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) 0 := by
  have hd : fderiv ℝ (pointed Φ) 0 = ContinuousLinearMap.id ℝ Point := by
    ext v
    unfold frame at hf
    rw [← jac_action he, hf, Matrix.one_mulVec]
    rfl
  rw [← hd]
  exact he.hasFDerivAt

theorem Link.orthogonal (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    (frame Φ)ᵀ * frame Φ = 1 := by
  obtain ⟨_, _, he, _⟩ := T.extension
  exact he.frame

theorem Link.project_pointed (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    ∀ᶠ p in innerEnd, spat (Φ p) = pointed Φ (spat p) := by
  have hs : Tendsto spat innerEnd puncture := tendsto_comap
  filter_upwards [T.project, hs.eventually (pointed_eq Φ)] with p hp he
  exact hp.trans he.symm

theorem Link.block (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    ∀ᶠ p in innerEnd, jacMat Φ p =
      affA 1 (fun j => jacMat Φ p 0 j.succ) (jacMat (pointed Φ) (spat p)) := by
  have hs : Tendsto spat innerEnd puncture := tendsto_comap
  filter_upwards [inner_stable T.project_pointed, hs.eventually T.pointed_smooth, T.diff, T.time]
    with p hp hd hΦ ht
  have h0 (i : Fin 4) : jacMat Φ p i 0 = vector i := by
    rw [jacMat_apply_eq hΦ]
    exact congrFun ht i
  ext i j
  cases j using Fin.cases with
  | zero => rw [h0]; fin_cases i <;> simp [vector, affA]
  | succ j =>
    cases i using Fin.cases with
    | zero => fin_cases j <;> rfl
    | succ i =>
      rw [affA_succ_succ]
      have he : (fun z => Φ z i.succ) =ᶠ[𝓝 p] ((fun z => pointed Φ z i) ∘ spatL) :=
        hp.mono fun _ h => congrFun h i
      have hf : DifferentiableAt ℝ (fun y => pointed Φ y i) (spatL p) :=
        differentiableAt_pi.mp (hd.differentiableAt (by norm_num)) i
      change pd j.succ (fun z => Φ z i.succ) p = _
      rw [pd_congr he, pd_of_hasFDerivAt (hf.hasFDerivAt.comp p spatL.hasFDerivAt),
        ContinuousLinearMap.comp_apply, spatL_single_succ]
      rfl

theorem Link.det_limit (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    Tendsto (fun p => (jacMat Φ p).det) innerEnd (𝓝 (frame Φ).det) := by
  obtain ⟨_, _, he, _⟩ := T.extension
  have hd : ContDiffAt ℝ 3 (fun z => (jacMat (pointed Φ) z).det) 0 := by
    simp_rw [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
      (contDiffAt_prod fun i _ => contDiffAt_jacMat he.regular (by simp) (σ i) i)
  have hs : Tendsto spat innerEnd (𝓝 (0 : Point)) :=
    (show Tendsto spat innerEnd puncture from tendsto_comap).mono_right nhdsWithin_le_nhds
  refine (hd.continuousAt.tendsto.comp hs).congr' ?_
  filter_upwards [T.block] with p h
  rw [h, det_affA, one_mul]
  rfl

theorem Link.oriented_iff (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    Oriented innerEnd Φ ↔ (frame Φ).det = 1 := by
  have : puncture.NeBot := by unfold puncture; infer_instance
  have : innerEnd.NeBot := (slice_tendsto puncture).neBot
  constructor
  · intro h
    have he := ge_of_tendsto T.det_limit (h.mono fun _ hx => hx.le)
    simpa only [one_mul, abs_of_nonneg he] using
      abs_sign_det T.orthogonal (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  · intro h
    exact T.det_limit.eventually (lt_mem_nhds (by rw [h]; norm_num))

theorem pointed_rotate (O : Eikonal.Mat) (ε : ℝ) (Φ : Transform) :
    pointed (orientProduct O ε ∘ Φ) = orientSpace O ∘ pointed Φ := by
  funext x
  by_cases hx : x = 0
  · simp [hx, pointed_zero, orient_zero]
  simp [pointed, Function.update_of_ne hx, project3, orient_spat]

theorem Bare.remove_time (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) (ht : Time innerEnd Φ ε) :
    Link innerEnd innerEnd A.metric (B.rotate hO hε).metric
      (orientProduct Oᵀ ε ∘ Φ) (Ψ ∘ orientProduct O ε) := by
  have U := (B.rotate_bare hO hε).reverse inner_stable
  have h := T.compose_time U ht (orient_time Oᵀ ε)
  rw [show ε * ε = 1 from by rcases hε with rfl | rfl <;> norm_num] at h
  exact (T.compose U).link h

theorem Bare.frame_data (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hε : ε = 1 ∨ ε = -1) (ht : Time innerEnd Φ ε) :
    DifferentiableAt ℝ (pointed Φ) 0 ∧ (frame Φ)ᵀ * frame Φ = 1 := by
  have U := T.remove_time (O := 1) (by simp) hε ht
  have he : pointed (orientProduct (1 : Eikonal.Mat)ᵀ ε ∘ Φ) = pointed Φ := by
    rw [pointed_rotate]
    ext x i
    simp [orientSpace]
  obtain ⟨_, _, h, _⟩ := U.extension
  have h₁ := h.regular
  have h₂ := U.orthogonal
  unfold frame at h₂
  rw [he] at h₁ h₂
  exact ⟨h₁.differentiableAt (by simp), h₂⟩

theorem Bare.centered_action (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (ha : Centered A.moments) (hb : Centered B.moments) (hε : ε = 1 ∨ ε = -1)
    (ht : Time innerEnd Φ ε) :
    A.moments = action (frame Φ) ε B.moments := by
  obtain ⟨hd, hO⟩ := T.frame_data hε ht
  have U := T.remove_time hO hε ht
  rw [← B.rotate_moments hO hε]
  refine U.common_frame ha ((B.rotate_centered hO hε).mpr hb) ?_
  have hf := (orient_smooth (frame Φ)ᵀ (pointed Φ 0)).differentiableAt
  refine frame_derivative ?_ ?_
  · rw [pointed_rotate]
    exact hf.comp 0 hd
  · rw [frame, pointed_rotate, compose_jac hf hd, orient_jac]
    exact hO

theorem Link.centered_action (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ)
    (ha : Centered A.moments) (hb : Centered B.moments) :
    A.moments = action (frame Φ) 1 B.moments :=
  T.bare.centered_action ha hb (Or.inl rfl) T.preserves_time

end

end StationaryEnds.Punctured
