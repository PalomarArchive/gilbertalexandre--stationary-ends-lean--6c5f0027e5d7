module

public import StationaryEnds.MarkedRecovery
public import StationaryEnds.VacuumEnd.RadialShiftDecay

/-!
# The monopole obstruction on the same orbit as the prescribed moments

Keep the solution of the contraction, its equations and its exact
undilated moments together. The existence of a smooth shift on any tail
forces the current monopole of this solution to vanish, even when the
primitive is initially supplied for a different representative with the
same moments.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix CoordinateHansen SectionChange XSpace
open scoped ContDiff

noncomputable section

/-- The analytic contraction output, including the evaluated field equations. -/
structure Construction where
  ρ : ℝ
  pos : 0 < ρ
  U : Pot2
  small : ‖U‖ ≤ delta0
  lap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
    ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
      evalX (calF U).1 x ∧
    ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
      evalX (calF U).2 x
  sol : IsRadialEESolution (ρ / 4) (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1))
    (undilPot ρ (evalX U.2))

namespace Construction

def orbit (D : Construction) : Orbit :=
  ⟨D.ρ / 4, div_pos D.pos (by norm_num), _, _, _, D.sol⟩

theorem prescribe {M J : Moments} (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n)
    (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ D : Construction, D.orbit.mass = M ∧ D.orbit.current = J := by
  obtain ⟨ρ, hρ, U, hU, -, -, hm, hj, hlap, h1, h2⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  have hs := Theorem1.isRadialEESolution_hom (inv_pos.mpr hρ)
    (Theorem1.isRadialEESolution_gEv hU hm hj hlap h1 h2)
  rw [show (1 / 4 : ℝ) / ρ⁻¹ = ρ / 4 by field_simp] at hs
  let D : Construction := ⟨ρ, hρ, U, hU, hlap, hs⟩
  refine ⟨D, ?_, ?_⟩ <;> funext n
  · rw [(D.orbit.jets n).1]
    exact stfProj_taylorTensor_undilPot hρ hm n
  · rw [(D.orbit.jets n).2]
    exact stfProj_taylorTensor_undilPot hρ hj n

theorem current_zero (D : Construction) : D.orbit.current 0 = 0 ↔ evalX D.U.2 0 = 0 := by
  rw [(D.orbit.jets 0).2, stfProj_rank_zero]
  have h : taylorTensor 0 D.orbit.J = (D.ρ⁻¹ * evalX D.U.2 0) • unitTensor0 := by
    ext i
    simp [taylorTensor, iteratedFDeriv_zero_apply, unitTensor0, orbit, undilPot]
  rw [h, smul_eq_zero, mul_eq_zero]
  simp [unitTensor0_ne_zero, D.pos.ne']

theorem twist_scale (D : Construction) (x : E3) :
    D.orbit.twist x = -(D.ρ • twistFormE3 D.U (D.ρ • x)) := by
  change undilTwistPaper D.ρ D.U x = _
  rw [undilTwistPaper_eq D.U D.pos, twistFormPaper_eq_neg, smul_neg]

theorem pull_shift (D : Construction) {R s : ℝ} {α : Shift} {n : WithTop ℕ∞}
    (hs : D.ρ * R ≤ s) (hn : n ≠ 0) (hc : ContDiffOn ℝ n α (exterior R))
    (hp : ∀ y ∈ exterior R, ∀ u v,
      fderiv ℝ α y u v - fderiv ℝ α y v u = D.orbit.twist y u v) :
    ContDiffOn ℝ n (-undilShift D.ρ⁻¹ α) (exterior s) ∧
    ∀ y ∈ exterior s, ∀ u v,
      fderiv ℝ (-undilShift D.ρ⁻¹ α) y u v - fderiv ℝ (-undilShift D.ρ⁻¹ α) y v u =
        twistFormE3 D.U y u v := by
  have hρ := D.pos
  have hmap : MapsTo (fun x => D.ρ⁻¹ • x) (exterior s) (exterior (E := E3) R) := by
    intro x hx
    have h : D.ρ * R < ‖x‖ := hs.trans_lt hx
    change R < ‖D.ρ⁻¹ • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), lt_inv_mul_iff₀ hρ]
    exact h
  have hβ : ContDiffOn ℝ n (undilShift D.ρ⁻¹ α) (exterior s) :=
    hc.comp (contDiff_const_smul D.ρ⁻¹).contDiffOn hmap
  refine ⟨hβ.neg, ?_⟩
  intro x hx u v
  have hd := ((hc.differentiableOn hn _ (hmap hx)).differentiableAt
    ((isOpen_exterior _).mem_nhds (hmap hx)))
  have he := hp _ (hmap hx) u v
  rw [D.twist_scale, smul_inv_smul₀ hρ.ne'] at he
  simp only [fderiv_neg, _root_.neg_apply, fderiv_undilShift hd, _root_.smul_apply,
    smul_eq_mul] at he ⊢
  field_simp at he ⊢
  linarith

theorem necessary (D : Construction) {R : ℝ} {α : Shift}
    (hc : ContDiffOn ℝ 1 α (exterior R))
    (hp : ∀ y ∈ exterior R, ∀ u v,
      fderiv ℝ α y u v - fderiv ℝ α y v u = D.orbit.twist y u v) :
    D.orbit.current 0 = 0 := by
  rw [D.current_zero]
  by_contra hn
  obtain ⟨r, hr, hr', hnear⟩ := exists_radius D.U
  obtain ⟨K, hK, hm⟩ := twistForm_monopole (compactData_U D.small hr hr' hnear)
  let s := max (2 / r) (D.ρ * R)
  have hmono (x : E3) (hx : s < ‖x‖) := hm x ((le_max_left _ _).trans_lt hx)
  have hno := nut_flux_obstruction (R₀ := s) (F := twistFormE3 D.U)
    (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hn) hK hmono
  exact hno ⟨_, D.pull_shift (le_max_right _ _) one_ne_zero hc hp⟩

end Construction

theorem Representative.current_zero (A : Representative) : A.orbit.current 0 = 0 := by
  obtain ⟨hm, hj, hfm, hfj⟩ := A.orbit.bounds
  obtain ⟨D, hM, hJ⟩ := Construction.prescribe hm hj hfm hfj
  obtain ⟨s, -, he⟩ := Orbit.physical_of_moments (P := D.orbit) (Q := A.orbit) hM hJ
  let R := max s A.R
  have hr : A.R ≤ R := le_max_right _ _
  rw [← hJ]
  refine D.necessary ((A.smooth_mono hr).of_le (by simp)) ?_
  intro x hx u v
  have h : s < eucR (WithLp.ofLp x) := by
    rw [← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
    exact (le_max_left _ _).trans_lt hx
  rw [A.primitive x (hr.trans_lt hx), ← WithLp.toLp_ofLp 2 x, (he _ h).2.2.2]

/-- The constructed shift with the manuscript sign supplies a smooth
representative of this very orbit. -/
theorem Construction.realize (D : Construction) (hj : D.orbit.current 0 = 0) :
    ∃ A : Representative, A.orbit = D.orbit ∧ ADM.Scaled 2 A.α := by
  have hJ := D.current_zero.mp hj
  obtain ⟨s, K, hs, -, -, α, hc, hp⟩ := exists_C3_shift_twist D.small D.lap hJ
  have hρ := D.pos
  let R := s / D.ρ
  have hr : 0 < R := div_pos (by linarith) hρ
  have hmap : MapsTo (fun x => D.ρ • x) (exterior R) (exterior (E := E3) s) := by
    intro x hx
    change s < ‖D.ρ • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_comm]
    exact (div_lt_iff₀ hρ).mp hx
  let β := undilShift D.ρ (-α)
  have hβ : ContDiffOn ℝ 3 β (exterior R) :=
    hc.neg.comp (contDiff_const_smul D.ρ).contDiffOn hmap
  have he (x : E3) (hx : x ∈ exterior R) :
      (∀ u v, fderiv ℝ β x u v - fderiv ℝ β x v u = D.orbit.twist x u v) ∧
      β x x = 0 ∧ ‖β x‖ ≤ K / D.ρ ^ 2 / ‖x‖ ^ 2 := by
    have hd : DifferentiableAt ℝ (-α) (D.ρ • x) :=
      ((hc.differentiableOn (by norm_num) _ (hmap hx)).differentiableAt
        ((isOpen_exterior _).mem_nhds (hmap hx))).neg
    obtain ⟨ht, hs', hb⟩ := hp _ (hmap hx)
    refine ⟨fun u v => ?_, ?_, ?_⟩
    · unfold β
      rw [fderiv_undilShift hd, fderiv_undilShift hd, D.twist_scale, fderiv_neg]
      simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, ← ht u v]
      ring
    · change α (D.ρ • x) (D.ρ • x) = 0 at hs'
      rw [map_smul, smul_eq_mul] at hs'
      simpa [β, undilShift] using (mul_eq_zero.mp hs').resolve_left hρ.ne'
    · change ‖α (D.ρ • x)‖ ≤ K / ‖D.ρ • x‖ ^ 2 at hb
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow, ← div_div] at hb
      simpa [β, undilShift] using hb
  obtain ⟨r, hr₀, hr₁, hnear⟩ := exists_radius D.U
  have hD := compactData_U D.small hr₀ hr₁ hnear
  have hsc := ADM.scaled_radial_shift hD hJ hρ hr (hβ.of_le (by norm_num)) he
  obtain ⟨t, _, ht⟩ := ADM.eventually_iff.mp hsc.smooth
  have hreg : ContDiffOn ℝ ∞ β (exterior (max R t)) :=
    fun x hx => (ht x ((le_max_right _ _).trans_lt hx)).contDiffWithinAt
  exact ⟨⟨D.orbit, β, max R t, hr.trans_le (le_max_left _ _), hreg,
    fun x hx => (he x ((le_max_left R t).trans_lt (show max R t < ‖x‖ from hx))).1⟩, rfl, hsc⟩

/-- Exactly the admissible moment pairs in the analytic radial classification. -/
def Admissible (m : Moments × Moments) : Prop :=
  (∀ n, m.1 n ∈ stf n) ∧ (∀ n, m.2 n ∈ stf n) ∧
  FactorialClass m.1 ∧ FactorialClass m.2 ∧ m.2 0 = 0

theorem admissible (A : Germ) : Admissible (moments A) := by
  refine Quotient.inductionOn A ?_
  intro a
  obtain ⟨hm, hj, hfm, hfj⟩ := a.orbit.bounds
  exact ⟨hm, hj, hfm, hfj, a.current_zero⟩

theorem realize_admissible {m : Moments × Moments} (h : Admissible m) :
    ∃ A : Representative, A.moments = m ∧ ADM.Scaled 2 A.α := by
  obtain ⟨hm, hj, hfm, hfj, h0⟩ := h
  obtain ⟨D, hM, hJ⟩ := Construction.prescribe hm hj hfm hfj
  obtain ⟨A, ha, hd⟩ := D.realize (by rw [hJ, h0])
  refine ⟨A, ?_, hd⟩
  rw [Representative.moments, ha, hM, hJ]

theorem range_moments : Set.range moments = {m | Admissible m} := by
  ext m
  constructor
  · rintro ⟨A, rfl⟩
    exact admissible A
  · intro h
    obtain ⟨A, hm, -⟩ := realize_admissible h
    exact ⟨Quotient.mk Representative.sameGerm A, hm⟩

/-- Classification by the actual moment map on the quotient by full-tail time changes.
All representatives are expressed in radial coordinates at the given origin and frame. -/
theorem classification : Function.Bijective
    (fun A : Germ => (⟨moments A, admissible A⟩ : {m // Admissible m})) := by
  constructor
  · intro A B h
    exact injective_moments (congrArg Subtype.val h)
  · intro m
    have h : m.val ∈ Set.range moments := by rw [range_moments]; exact m.property
    obtain ⟨A, hA⟩ := h
    exact ⟨A, Subtype.ext hA⟩

end

end StationaryEnds.Marked
