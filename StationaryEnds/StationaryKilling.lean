module

public import StationaryEnds.KillingHessian
public import StationaryEnds.VacuumEnd.InvariantDecay

/-!
# Stationary Killing fields preserve the observer geometry

The time, mixed and space components of the Killing equation successively
give the invariance of `V`, of `dt + α`, and of the rest metric `V⁻¹γ`.
Antisymmetrizing the differentiated mixed equation gives invariance of
the curvature `dα`. All identities are proved on the zero time section.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix ADM

/-- Recover the derivative in an arbitrary direction from its components. -/
theorem direction_eq_sum_pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * pd i f x := by
  have e : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, pd]

/-- The zero time section of the stationary coordinates. -/
def zeroSection : Coord →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i

theorem zeroSection_apply (x : Coord) : zeroSection x = Fin.cons (0:ℝ) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem spat_zeroSection (x : Coord) : spat (zeroSection x) = x := by
  funext i
  rw [zeroSection_apply, spat]
  simp

theorem zeroSection_single (i : Fin 3) : zeroSection (Pi.single i 1) = Pi.single i.succ 1 := by
  funext j
  rw [zeroSection_apply]
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [Pi.single_apply]

theorem pd_zeroSection {f : (Fin 4 → ℝ) → ℝ} {x : Coord}
    (hf : DifferentiableAt ℝ f (zeroSection x)) (i : Fin 3) :
    pd i (fun y => f (zeroSection y)) x = pd i.succ f (zeroSection x) := by
  have hd := hf.hasFDerivAt.comp x zeroSection.hasFDerivAt
  rw [pd_of_hasFDerivAt (f := fun y => f (zeroSection y)) hd,
    ContinuousLinearMap.comp_apply, zeroSection_single]
  rfl

/-- The spatial projection of a vector field, restricted to the zero section. -/
def killingProjection (Y : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Coord) : Coord :=
  spat (Y (zeroSection x))

/-- The time component on the same section. -/
def killingHeight (Y : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Coord) : ℝ :=
  Y (zeroSection x) 0

theorem contDiffAt_killingProjection {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Coord} {m : WithTop ℕ∞} (hY : ContDiffAt ℝ m Y (zeroSection x)) :
    ContDiffAt ℝ m (killingProjection Y) x :=
  spatL.contDiff.contDiffAt.comp x (hY.comp x zeroSection.contDiff.contDiffAt)

theorem contDiffAt_killingHeight {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Coord} {m : WithTop ℕ∞} (hY : ContDiffAt ℝ m Y (zeroSection x)) :
    ContDiffAt ℝ m (killingHeight Y) x :=
  (contDiffAt_pi.mp hY 0).comp x zeroSection.contDiff.contDiffAt

/-- The Lie derivative of the shift is minus the differential of the time component. -/
def PreservesConnectionAt (α b : Coord → Coord) (a : Coord → ℝ) (x : Coord) : Prop :=
  ∀ i, pd i a x + (∑ k, (b x k * pd k (fun y => α y i) x +
    α x k * pd i (fun y => b y k) x)) = 0

/-- The coordinate Lie derivative of the shift curvature vanishes. -/
def PreservesCurlAt (α b : Coord → Coord) (x : Coord) : Prop :=
  ∀ i j, (∑ k, (b x k * pd k (fun y => shiftCurl α y i j) x +
    shiftCurl α x k j * pd i (fun y => b y k) x +
    shiftCurl α x i k * pd j (fun y => b y k) x)) = 0

section Components

variable {V : Coord → ℝ} {α : Coord → Coord} {γ : Coefficients} {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}
  {x : Coord}

private theorem stationary_component {E : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hE : ∀ i j, DifferentiableAt ℝ (fun y => E y i j) x)
    (hK : KillingAt (fun p => E (spat p)) Y (zeroSection x)) (i j : Fin 4) :
    E x 0 j * pd i (fun p => Y p 0) (zeroSection x) +
    E x i 0 * pd j (fun p => Y p 0) (zeroSection x) +
    (∑ k : Fin 3, (killingProjection Y x k * pd k (fun y => E y i j) x +
      E x k.succ j * pd i (fun p => Y p k.succ) (zeroSection x) +
      E x i k.succ * pd j (fun p => Y p k.succ) (zeroSection x))) = 0 := by
  have hd : DifferentiableAt ℝ (fun y => E y i j) (spat (zeroSection x)) := by
    rw [spat_zeroSection]; exact hE i j
  have e := hK i j
  rw [Fin.sum_univ_succ] at e
  simp only [pd_spat_zero hd, pd_spat_succ hd, spat_zeroSection, mul_zero, zero_add] at e
  exact e

/-- On the zero time section, the condition `[∂ₜ,Y]=0` at a point makes the
spatial projection preserve the lapse squared, the stationary connection,
and the observer metric there. -/
theorem KillingAt.stationary (hK : KillingAt (stat4 V α γ) Y (zeroSection x))
    (hV : DifferentiableAt ℝ V x) (hv : V x ≠ 0) (hα : DifferentiableAt ℝ α x)
    (hγ : ∀ i j, DifferentiableAt ℝ (fun y => γ y i j) x)
    (hY : DifferentiableAt ℝ Y (zeroSection x)) (ht : pd 0 Y (zeroSection x) = 0) :
    fderiv ℝ V x (killingProjection Y x) = 0 ∧
    PreservesConnectionAt α (killingProjection Y) (killingHeight Y) x ∧
    KillingAt (fun y => (V y)⁻¹ • γ y) (killingProjection Y) x := by
  let E (y : Coord) := stationaryMetric4D (V y) (α y) (γ y)
  let q (y : Coord) := (V y)⁻¹ • γ y
  have hdα := differentiableAt_pi.mp hα
  have hdq (i j : Fin 3) : DifferentiableAt ℝ (fun z => q z i j) x :=
    (hV.inv hv).fun_mul (hγ i j)
  have hE (r s : Fin 4) : DifferentiableAt ℝ (fun z => E z r s) x := by
    refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
    · simp only [E, stationaryMetric4D_zero_zero]; exact hV.neg
    · simp only [E, stationaryMetric4D_zero_succ]; exact hV.neg.fun_mul (hdα j)
    · simp only [E, stationaryMetric4D_succ_zero]; exact hV.neg.fun_mul (hdα i)
    · simp only [E, stationaryMetric4D_succ_succ]
      exact (hdq i j).fun_sub ((hV.fun_mul (hdα i)).fun_mul (hdα j))
  have hcomp := stationary_component hE hK
  have htd (k : Fin 4) : pd 0 (fun p => Y p k) (zeroSection x) = 0 := by
    rw [← pd_vec_component hY, ht, Pi.zero_apply]
  have hya (i : Fin 3) :
      pd i.succ (fun p => Y p 0) (zeroSection x) = pd i (killingHeight Y) x :=
    (pd_zeroSection (differentiableAt_pi.mp hY 0) i).symm
  have hyb (i k : Fin 3) :
      pd i.succ (fun p => Y p k.succ) (zeroSection x) =
        pd i (fun z => killingProjection Y z k) x :=
    (pd_zeroSection (differentiableAt_pi.mp hY k.succ) i).symm
  have hnorm : ∑ k, killingProjection Y x k * pd k V x = 0 := by
    have e := hcomp 0 0
    simp only [E, stationaryMetric4D_zero_zero, htd, mul_zero, zero_add, add_zero,
      pd_neg hV, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at e
    exact e
  have hc : PreservesConnectionAt α (killingProjection Y) (killingHeight Y) x := by
    intro i
    have e := hcomp 0 i.succ
    have hmixed (k : Fin 3) : pd k (fun y => E y 0 i.succ) x =
        -pd k V x * α x i + -V x * pd k (fun y => α y i) x := by
      have es : (fun y => E y 0 i.succ) = fun y => -V y * α y i :=
        funext fun _ => stationaryMetric4D_zero_succ i
      rw [es, pd_mul (f := fun y => -V y) hV.neg (hdα i), pd_neg hV]
    simp only [hmixed, htd, hya, hyb, mul_zero, zero_add, add_zero] at e
    simp only [E, stationaryMetric4D_zero_zero, stationaryMetric4D_zero_succ] at e
    apply mul_left_cancel₀ hv
    simp only [Fin.sum_univ_three] at e hnorm ⊢
    linear_combination -e - α x i * hnorm
  refine ⟨(direction_eq_sum_pd _ _ _).trans hnorm, hc, ?_⟩
  intro i j
  have e := hcomp i.succ j.succ
  have hqij (k : Fin 3) : pd k (fun y => E y i.succ j.succ) x =
      pd k (fun y => q y i j) x -
        ((pd k V x * α x i + V x * pd k (fun y => α y i) x) * α x j +
          V x * α x i * pd k (fun y => α y j) x) := by
    have es : (fun y => E y i.succ j.succ) =
        fun y => q y i j - V y * α y i * α y j := funext fun _ => stationaryMetric4D_succ_succ i j
    rw [es, pd_sub (hdq i j) ((hV.fun_mul (hdα i)).fun_mul (hdα j)),
      pd_mul (hV.fun_mul (hdα i)) (hdα j), pd_mul hV (hdα i)]
  simp only [hya, hyb, hqij] at e
  simp only [E, stationaryMetric4D_zero_succ, stationaryMetric4D_succ_zero,
    stationaryMetric4D_succ_succ] at e
  simp only [q, Matrix.smul_apply, smul_eq_mul] at e ⊢
  have hi := hc i
  have hj := hc j
  simp only [Fin.sum_univ_three] at e hnorm hi hj ⊢
  linear_combination e + V x * α x j * hi + V x * α x i * hj + α x i * α x j * hnorm

/-- Exterior differentiation removes the time component from the invariance
of `dt + α`. -/
theorem PreservesConnectionAt.curl {a : Coord → ℝ} {b : Coord → Coord}
    (hc : ∀ᶠ z in 𝓝 x, PreservesConnectionAt α b a z)
    (hα : ContDiffAt ℝ 2 α x) (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    PreservesCurlAt α b x := by
  have hαc := contDiffAt_pi.mp hα
  have hbc := contDiffAt_pi.mp hb
  have hb' (k : Fin 3) := (hbc k).differentiableAt (by norm_num)
  have hα' (k : Fin 3) := (hαc k).differentiableAt (by norm_num)
  have hdb (i k : Fin 3) := differentiableAt_pd_of_c2 (hbc k) i
  have hdα (i k : Fin 3) := differentiableAt_pd_of_c2 (hαc k) i
  let C (i j k : Fin 3) := pd i (fun z => b z k) x * pd k (fun z => α z j) x +
    b x k * pd i (pd k (fun z => α z j)) x +
    (pd i (fun z => α z k) x * pd j (fun z => b z k) x +
      α x k * pd i (pd j (fun z => b z k)) x)
  have he (i j : Fin 3) : pd i (pd j a) x + ∑ k, C i j k = 0 := by
    have h₁ (k : Fin 3) := (hb' k).fun_mul (hdα k j)
    have h₂ (k : Fin 3) := (hα' k).fun_mul (hdb j k)
    have h₃ (k : Fin 3) := (h₁ k).fun_add (h₂ k)
    have hev : (fun z => pd j a z + ∑ k, (b z k * pd k (fun y => α y j) z +
        α z k * pd j (fun y => b y k) z)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hc.mono fun _ hz => hz j
    have e := pd_eventually_const hev i
    rw [pd_add (differentiableAt_pd_of_c2 ha j) (DifferentiableAt.fun_sum fun k _ => h₃ k),
      pd_sum _ fun k _ => h₃ k] at e
    rw [← e]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_add (h₁ k) (h₂ k), pd_mul (hb' k) (hdα k j), pd_mul (hα' k) (hdb j k)]
  intro i j
  have e : ∑ k, (C i j k - C j i k) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h := he j i
    rw [pd_comm ha j i] at h
    linear_combination he i j - h
  rw [← e]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [shiftCurl, C]
  rw [pd_sub (hdα i j) (hdα j i), pd_comm (hbc k) j i, pd_comm (hαc j) k i,
    pd_comm (hαc i) k j]
  ring

/-- The projected Killing field preserves the stationary scalar, rest metric
and shift curvature. The Killing and commutation equations are only required
on the section, in a neighborhood of the point. -/
theorem stationary_killing_projection
    (hK : ∀ᶠ z in 𝓝 x, KillingAt (stat4 V α γ) Y (zeroSection z))
    (ht : ∀ᶠ z in 𝓝 x, pd 0 Y (zeroSection z) = 0)
    (hV : ContDiffAt ℝ 2 V x) (hv : V x ≠ 0) (hα : ContDiffAt ℝ 2 α x)
    (hγ : ∀ i j, ContDiffAt ℝ 2 (fun y => γ y i j) x)
    (hY : ContDiffAt ℝ 2 Y (zeroSection x)) :
    fderiv ℝ V x (killingProjection Y x) = 0 ∧
    (∀ᶠ z in 𝓝 x, KillingAt (fun y => (V y)⁻¹ • γ y) (killingProjection Y) z) ∧
    PreservesCurlAt α (killingProjection Y) x := by
  have hg : ∀ᶠ z in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun y => γ y i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      eventually_differentiableAt_of_c2 (hγ i j)
  have hy : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 Y (zeroSection z) :=
    (zeroSection.continuous.tendsto x).eventually (hY.eventually (by simp))
  have hall : ∀ᶠ z in 𝓝 x,
      fderiv ℝ V z (killingProjection Y z) = 0 ∧
      PreservesConnectionAt α (killingProjection Y) (killingHeight Y) z ∧
      KillingAt (fun y => (V y)⁻¹ • γ y) (killingProjection Y) z := by
    filter_upwards [hK, ht, hg, hy, hα.eventually (by simp),
      hV.continuousAt.eventually_ne hv, eventually_differentiableAt_of_c2 hV]
      with z hk h0 hg' hy' ha' hv' hV'
    exact hk.stationary hV' hv' (ha'.differentiableAt (by norm_num)) hg'
      (hy'.differentiableAt (by norm_num)) h0
  exact ⟨hall.self_of_nhds.1, hall.mono fun _ hz => hz.2.2,
    PreservesConnectionAt.curl (hall.mono fun _ hz => hz.2.1) hα
      (contDiffAt_killingHeight hY) (contDiffAt_killingProjection hY)⟩

end Components

end StationaryEnds
