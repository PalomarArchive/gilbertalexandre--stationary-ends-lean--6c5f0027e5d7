module

public import StationaryEnds.ExteriorExact
public import StationaryEnds.UndilatedAndADM

/-!
# Changes of time section on the full stationary product tail

For smooth shifts with equal exterior derivatives, exactness supplies a
smooth potential f. The spacetime map (t,y) ↦ (t + f(y),y) has explicit
inverse, determinant one and fixes the normalized time vector. Its metric
pullback is verified using the actual Fréchet derivative matrix.
-/

@[expose] public section

namespace StationaryEnds.SectionChange

open Filter Topology Set Matrix
open scoped ContDiff

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Event := Fin 4 → ℝ
abbrev Shift := E3 → E3 →L[ℝ] ℝ
abbrev Metric := Space → Matrix (Fin 3) (Fin 3) ℝ
abbrev Spacetime := Event → Matrix (Fin 4) (Fin 4) ℝ

def vector : Event := Pi.single 0 1

def space : Event →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp spatL

theorem space_eq (p : Event) : space p = WithLp.toLp 2 (spat p) := rfl

theorem space_norm (p : Event) : ‖space p‖ = eucR (spat p) := norm_toLp_eq_eucR _

theorem space_zero : space vector = 0 := by
  rw [space, ContinuousLinearMap.comp_apply, vector, spatL_single_zero, map_zero]

theorem space_succ (k : Fin 3) : space (Pi.single k.succ 1) = EuclideanSpace.single k 1 := by
  rw [space, ContinuousLinearMap.comp_apply, spatL_single_succ]
  rfl

def tail (R : ℝ) := {p : Event | R < eucR (spat p)}

theorem tail_open (R : ℝ) : IsOpen (tail R) := by
  convert (isOpen_exterior R).preimage space.continuous using 1
  ext p
  simp only [tail, mem_ofPred_eq, mem_preimage, exterior, space_norm]

def change (f : E3 → ℝ) (p : Event) : Event := p + f (space p) • vector

theorem spat_change (f : E3 → ℝ) (p : Event) : spat (change f p) = spat p := by
  rw [← spatL_apply, change, map_add, map_smul, vector, spatL_single_zero, smul_zero, add_zero,
    spatL_apply]

theorem space_change (f : E3 → ℝ) (p : Event) : space (change f p) = space p := by
  rw [space_eq, spat_change, space_eq]

theorem inv_change (f : E3 → ℝ) : Function.LeftInverse (change (-f)) (change f) := by
  intro p
  rw [change, space_change, change, Pi.neg_apply, neg_smul, add_neg_cancel_right]

theorem change_inv (f : E3 → ℝ) : Function.RightInverse (change (-f)) (change f) := by
  intro p
  rw [change, space_change, change, Pi.neg_apply, neg_smul, neg_add_cancel_right]

variable {p : Event} {f : E3 → ℝ} {R : ℝ} {a : E3 →L[ℝ] ℝ}

theorem change_smooth (hf : ContDiffOn ℝ ∞ f (exterior R)) :
    ContDiffOn ℝ ∞ (change f) (tail R) := by
  have hm : MapsTo space (tail R) (exterior R) := fun x hx => by
    change R < ‖space x‖
    rw [space_norm]
    exact hx
  exact contDiffOn_id.add ((hf.comp space.contDiff.contDiffOn hm).smul contDiffOn_const)

theorem derivative (hf : HasFDerivAt f a (space p)) :
    HasFDerivAt (change f) (ContinuousLinearMap.id ℝ Event + (a.comp space).smulRight vector) p :=
  (hasFDerivAt_id _).fun_add ((hf.comp p space.hasFDerivAt).smul_const vector)

theorem fixes_time (hf : HasFDerivAt f a (space p)) : fderiv ℝ (change f) p vector = vector := by
  rw [(derivative hf).fderiv]
  simp [space_zero]

theorem jacobian (hf : HasFDerivAt f a (space p)) :
    jacMat (change f) p = shiftMat (fun i => a (EuclideanSpace.single i 1)) := by
  ext i j
  rw [jacMat_apply_eq (derivative hf).differentiableAt, (derivative hf).fderiv]
  have h0 : space (Pi.single 0 1) = 0 := space_zero
  have h1 : space (Pi.single 1 1) = EuclideanSpace.single 0 1 := space_succ 0
  have h2 : space (Pi.single 2 1) = EuclideanSpace.single 1 1 := space_succ 1
  have h3 : space (Pi.single 3 1) = EuclideanSpace.single 2 1 := space_succ 2
  fin_cases i <;> fin_cases j <;> simp [shiftMat, vector, h0, h1, h2, h3]

theorem determinant (hf : HasFDerivAt f a (space p)) : (jacMat (change f) p).det = 1 := by
  rw [jacobian hf, det_shiftMat]

theorem pullback (hf : HasFDerivAt f a (space p))
    (V : Space → ℝ) (α : Space → Space) (γ : Metric) :
    pullMetric (change f) (stat4 V α γ) p =
      stationaryMetric4D (V (spat p))
        (α (spat p) + (fun i => a (EuclideanSpace.single i 1))) (γ (spat p)) := by
  rw [pullMetric, stat4, spat_change, jacobian hf, stationaryMetric4D_eq,
    stationaryMetric4D_eq, ← shiftMat_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- An orientation- and time-preserving isometry between full product tails
with the spatial coordinates fixed. -/
structure Isometry (R : ℝ) (g₁ g₂ : Spacetime) (Φ Ψ : Event → Event) : Prop where
  space_eq : ∀ p ∈ tail R, spat (Φ p) = spat p
  inverse_space : ∀ p ∈ tail R, spat (Ψ p) = spat p
  left : LeftInvOn Ψ Φ (tail R)
  right : RightInvOn Ψ Φ (tail R)
  smooth : ContDiffOn ℝ ∞ Φ (tail R)
  inverse_smooth : ContDiffOn ℝ ∞ Ψ (tail R)
  orientation : ∀ p ∈ tail R, (jacMat Φ p).det = 1
  time : ∀ p ∈ tail R, fderiv ℝ Φ p vector = vector
  metric : ∀ p ∈ tail R, pullMetric Φ g₂ p = g₁ p

/-- A shift primitive on the entire exterior, smooth to the order needed
for changes of section. -/
theorem exact_smooth {α₁ α₂ : Shift} (hR : 0 ≤ R)
    (h₁ : ContDiffOn ℝ ∞ α₁ (exterior R)) (h₂ : ContDiffOn ℝ ∞ α₂ (exterior R))
    (hd : ∀ x ∈ exterior R, ∀ u v,
      fderiv ℝ α₁ x u v - fderiv ℝ α₁ x v u = fderiv ℝ α₂ x u v - fderiv ℝ α₂ x v u) :
    ∃ f : E3 → ℝ, ContDiffOn ℝ ∞ f (exterior R) ∧
      ∀ x ∈ exterior R, HasFDerivAt f (α₁ x - α₂ x) x := by
  obtain ⟨f, hf⟩ := Exterior.shift_exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ))
    hR (h₁.differentiableOn (by simp)) (h₂.differentiableOn (by simp)) hd
  refine ⟨f, (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_exterior R)).mpr
    ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
      (h₁.sub h₂).congr (fun x hx => (hf x hx).fderiv)⟩, hf⟩

/-- Section changes give genuine isometries for all smooth primitives of
the same twist two-form. No rate of decay of the shifts is required. -/
theorem isometry {α₁ α₂ : Shift} (hR : 0 ≤ R)
    (h₁ : ContDiffOn ℝ ∞ α₁ (exterior R)) (h₂ : ContDiffOn ℝ ∞ α₂ (exterior R))
    (hd : ∀ x ∈ exterior R, ∀ u v,
      fderiv ℝ α₁ x u v - fderiv ℝ α₁ x v u = fderiv ℝ α₂ x u v - fderiv ℝ α₂ x v u)
    {V₁ V₂ : Space → ℝ} {γ₁ γ₂ : Metric}
    (hV : ∀ y, R < eucR y → V₁ y = V₂ y) (hγ : ∀ y, R < eucR y → γ₁ y = γ₂ y) :
    ∃ f : E3 → ℝ, ContDiffOn ℝ ∞ f (exterior R) ∧
      Isometry R (stat4 V₁ (shiftComp α₁) γ₁) (stat4 V₂ (shiftComp α₂) γ₂)
        (change f) (change (-f)) := by
  obtain ⟨f, hc, hf⟩ := exact_smooth hR h₁ h₂ hd
  have hm (p) (hp : p ∈ tail R) : space p ∈ exterior R := by
    change R < ‖space p‖
    rw [space_norm]
    exact hp
  refine ⟨f, hc, fun p _ => spat_change _ p, fun p _ => spat_change _ p,
    fun p _ => inv_change _ p, fun p _ => change_inv _ p,
    change_smooth hc, change_smooth hc.neg, fun p hp => determinant (hf _ (hm p hp)),
    fun p hp => fixes_time (hf _ (hm p hp)), ?_⟩
  intro p hp
  rw [pullback (hf _ (hm p hp)), stat4, hV (spat p) hp, hγ (spat p) hp]
  have hα : shiftComp α₂ (spat p) + (fun i =>
      (α₁ (space p) - α₂ (space p)) (EuclideanSpace.single i 1)) = shiftComp α₁ (spat p) := by
    funext i
    simp [space_eq, shiftComp]
  rw [hα]


theorem stationary_inj {V W : ℝ} {α β : Space} {γ δ : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : V ≠ 0) (he : stationaryMetric4D V α γ = stationaryMetric4D W β δ) :
    V = W ∧ α = β ∧ γ = δ := by
  have h0 := congrArg (fun G => G 0 0) he
  simp only [stationaryMetric4D_zero_zero, neg_inj] at h0
  subst W
  have hα : α = β := by
    funext i
    have h := congrArg (fun G => G 0 i.succ) he
    simp only [stationaryMetric4D_zero_succ] at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hn) h
  subst β
  refine ⟨rfl, rfl, ?_⟩
  ext i j
  have h := congrArg (fun G => G i.succ j.succ) he
  simp only [stationaryMetric4D_succ_succ, sub_left_inj] at h
  exact mul_left_cancel₀ (inv_ne_zero hn) h

def slice (x : Space) : Event := Fin.cons 0 x

theorem spat_slice (x : Space) : spat (slice x) = x := by
  funext i
  simp [spat, slice]

theorem slice_mem {x : Space} (hx : R < eucR x) : slice x ∈ tail R := by
  change R < eucR (spat (slice x))
  rwa [spat_slice]

theorem recover {V₁ V₂ : Space → ℝ} {α₁ α₂ : Shift} {γ₁ γ₂ : Metric}
    (h : Isometry R (stat4 V₁ (shiftComp α₁) γ₁) (stat4 V₂ (shiftComp α₂) γ₂)
        (change f) (change (-f)))
    (hf : ContDiffOn ℝ ∞ f (exterior R))
    {x : Space} (hx : R < eucR x) (hV : V₁ x ≠ 0) :
    V₁ x = V₂ x ∧ γ₁ x = γ₂ x ∧
      fderiv ℝ f (WithLp.toLp 2 x) = α₁ (WithLp.toLp 2 x) - α₂ (WithLp.toLp 2 x) := by
  have hs : space (slice x) = WithLp.toLp 2 x := by rw [space_eq, spat_slice]
  have hm : space (slice x) ∈ exterior R := by
    change R < ‖space (slice x)‖
    rwa [hs, norm_toLp_eq_eucR]
  have hd := ((hf.differentiableOn (by simp) _ hm).differentiableAt
    ((isOpen_exterior _).mem_nhds hm)).hasFDerivAt
  have he := (h.metric _ (slice_mem hx)).symm
  rw [pullback hd, stat4, spat_slice, hs] at he
  obtain ⟨h1, h2, h3⟩ := stationary_inj hV he
  refine ⟨h1, h3, ?_⟩
  have h4 (i : Fin 3) : fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single i 1) =
      (α₁ (WithLp.toLp 2 x) - α₂ (WithLp.toLp 2 x)) (EuclideanSpace.single i 1) := by
    have hi := congrFun h2 i
    simp only [shiftComp, Pi.add_apply, _root_.sub_apply] at hi ⊢
    linarith
  ext v
  have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h4]

theorem curl_eq {α₁ α₂ : Shift} (hf : ContDiffOn ℝ ∞ f (exterior R))
    (h₁ : DifferentiableOn ℝ α₁ (exterior R)) (h₂ : DifferentiableOn ℝ α₂ (exterior R))
    (hd : ∀ y ∈ exterior R, fderiv ℝ f y = α₁ y - α₂ y) (y : E3) (hy : y ∈ exterior R)
    (u v : E3) : fderiv ℝ α₁ y u v - fderiv ℝ α₁ y v u =
      fderiv ℝ α₂ y u v - fderiv ℝ α₂ y v u := by
  have hn := (isOpen_exterior R).mem_nhds hy
  have hc := (hf.contDiffAt hn).isSymmSndFDerivAt (by simp)
  have hh : fderiv ℝ f =ᶠ[𝓝 y] fun z => α₁ z - α₂ z :=
    Filter.eventually_of_mem hn hd
  have hs := hc u v
  rw [hh.fderiv_eq, fderiv_fun_sub ((h₁ _ hy).differentiableAt hn)
    ((h₂ _ hy).differentiableAt hn)] at hs
  simp only [_root_.sub_apply] at hs
  linarith

end

end StationaryEnds.SectionChange
