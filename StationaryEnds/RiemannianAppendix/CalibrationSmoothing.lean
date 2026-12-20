module

public import StationaryEnds.RiemannianAppendix.CalibrationFit

/-!
# A smooth phase in the prescribed class

Real increments average to a continuous global adjustment. In each
normal lift a local choice of angle turns the adjusted phase into
the normalized real average. This gives the same derivative estimate
in every orthonormal frame.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

open Kernel

variable {ψ : E3 → E3} {a K : ℝ} {k : ℕ}
  {A : Transition P R (4*ε) ψ} (I : Increment P Φ S o δ M f) (he : 0 < ε)

def corrected (y : E3) : Circle := f y + (mean he P Φ o I.w y : Circle)

def localized (x y : E3) := Stokes.angle (f y - f x) - Stokes.angle 0 + mean he P Φ o I.w y

def phase (y : E3) := Stokes.angle (corrected I he y)

def differential : Stokes.Form E3 := Stokes.differential (corrected I he)

theorem localized_coe (x y : E3) :
    (localized I he x y : Circle) = corrected I he y - f x := by
  rw [localized,AddCircle.coe_add,AddCircle.coe_sub,Stokes.angle_coe,Stokes.angle_coe,corrected]
  abel

theorem phase_coe (y : E3) : (phase I he y : Circle) = corrected I he y :=
  Stokes.angle_coe _

variable (H : Fit A Φ o p δ) (hp : p ∈ S) (hδ : 0 < δ)
include H hp hδ in
theorem shift_local :
    (fun y => Stokes.angle (f (ψ y) - f (ψ 0)) - Stokes.angle 0) =ᶠ[𝓝 0] shift A I := by
  have hb : 0 < dist p o := H.radius ▸ H.scale
  have hf := I.base p hp (ψ 0) (by rw [H.center,dist_self]; exact mul_pos hδ hb)
  have hg : ContinuousAt (fun y => Stokes.angle (f (ψ y) - f (ψ 0))) 0 :=
    (Stokes.angle_cont (show f (ψ 0) - f (ψ 0) ≠ Stokes.seam by
      rw [sub_self]; exact Stokes.seam_ne.symm)).comp (f := fun y => f (ψ y) - f (ψ 0))
      ((hf.comp H.smooth.continuous.continuousAt).sub continuousAt_const)
  have hm : centers ∈ 𝓝 (0:E3) := isOpen_ball.mem_nhds centers_zero
  have hm' := Stokes.difference hg ((H.shift_cont I hp).continuousAt hm)
    (show ∀ᶠ y in 𝓝 (0:E3), (Stokes.angle (f (ψ y) - f (ψ 0)) : Circle) =
      (shift A I y : Circle) from (show ∀ᶠ y in 𝓝 (0:E3), y ∈ centers from hm).mono fun y hy =>
        (Stokes.angle_coe _).trans (H.shift_eq I hp hy).symm)
  filter_upwards [hm'] with y hy
  simp only [sub_self,show shift A I 0 = 0 by simp [shift],sub_zero] at hy
  exact sub_eq_iff_eq_add.mpr hy

include H hp hδ in
theorem local_jet (hM : 0 < M) (hj : JetAt k K (localMean A I he) 0) :
    JetAt k (M*R*K) (localized I he (ψ 0) ∘ ψ) 0 := by
  have hg := hj.smul (M*R)
  rw [abs_of_pos (mul_pos hM H.scale)] at hg
  apply hg.congr
  filter_upwards [shift_local I H hp hδ] with z hz
  rw [Function.comp_apply,localized,hz,Pi.smul_apply,smul_eq_mul,localMean,
    mul_div_cancel₀ _ (mul_pos hM H.scale).ne']

theorem local_regular (hx : ContDiffAt ℝ ∞ (localized I he x) x) :
    ∃ u : E3 → ℝ, ContDiffAt ℝ ∞ u x ∧
      ∀ᶠ z in 𝓝 x, (phase I he z : Circle) = (u z : Circle) ∧
        fderiv ℝ u z = differential I he z := by
  let u := fun y => localized I he x y + Stokes.angle (f x)
  have hu : ContDiffAt ℝ ∞ u x := hx.add contDiffAt_const
  have he' (z : E3) : (u z : Circle) = corrected I he z := by
    unfold u
    rw [AddCircle.coe_add,localized_coe,Stokes.angle_coe,sub_add_cancel]
  refine ⟨u,hu,?_⟩
  filter_upwards [(hu.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
  exact ⟨(phase_coe I he z).trans (he' z).symm,
    (Stokes.differential_eq hz.continuousAt (Eventually.of_forall he')).symm⟩

theorem local_differential (hx : ContDiffAt ℝ ∞ (localized I he x) x) :
    fderiv ℝ (localized I he x) =ᶠ[𝓝 x] differential I he := by
  obtain ⟨u,hu,he'⟩ := local_regular I he hx
  have hv : ∀ᶠ z in 𝓝 x, (localized I he x z : Circle) =
      ((u z - Stokes.angle (f x) : ℝ) : Circle) := he'.mono fun z hz => by
    rw [localized_coe, AddCircle.coe_sub,Stokes.angle_coe,← hz.1,phase_coe]
  have hd := (Stokes.difference hx.continuousAt
    (hu.continuousAt.sub continuousAt_const) hv).fderiv (𝕜 := ℝ)
  filter_upwards [he',hd] with z hz h
  rw [fderiv_add_const] at h
  change fderiv ℝ (localized I he x) z = fderiv ℝ (fun y => u y - Stokes.angle (f x)) z at h
  rwa [fderiv_sub_const,hz.2] at h

theorem mean_continuous (hx : ContDiffAt ℝ ∞ (localized I he x) x) (hf : ContinuousAt f x) :
    ContinuousAt (mean he P Φ o I.w) x := by
  have hg : ContinuousAt (fun y => Stokes.angle (f y - f x)) x :=
    (Stokes.angle_cont (show f x - f x ≠ Stokes.seam by
      rw [sub_self]; exact Stokes.seam_ne.symm)).comp (f := fun y => f y - f x) (hf.sub continuousAt_const)
  exact (hx.continuousAt.sub (hg.sub (continuousAt_const (y := Stokes.angle 0)))).congr
    (Eventually.of_forall fun y => add_sub_cancel_left _ _)

def Regular (C : MetricConnection g) (Φ : E3 ≃ₜ X) (S : Set X) (o : X)
    (a K M : ℝ) (v : E3 → ℝ) (d : Stokes.Form E3) : Prop :=
  Spin.SmoothPhase (Φ ⁻¹' S) v d ∧
  ∀ x ∈ Φ ⁻¹' S, ∃ u : E3 → ℝ, ContDiffAt ℝ ∞ u x ∧ fderiv ℝ u =ᶠ[𝓝 x] d ∧
    ∀ B : C.Exponential Φ (Φ x),
      JetAt 3 (M * dist (Φ x) o * K) (u ∘ chart B a (dist (Φ x) o)) 0

variable [MeasurableSpace X] [ProperSpace X] {μ : Measure X} (h : Physical μ Φ g)

include h in
theorem regular (hδ : 0 < δ) (hM : 0 < M)
    (hj : ∀ x ∈ Φ ⁻¹' S, ∀ B : C.Exponential Φ (Φ x),
      ∃ A : Transition P (dist (Φ x) o) (4*ε) (chart B a (dist (Φ x) o)),
        Fit A Φ o (Φ x) δ ∧ JetAt 3 K (localMean A I he) 0) :
    Regular C Φ S o a K M (phase I he) (differential I he) ∧
      ContinuousOn (mean he P Φ o I.w) (Φ ⁻¹' S) := by
  have hu (x : E3) (hx : x ∈ Φ ⁻¹' S) (B : C.Exponential Φ (Φ x)) :
      ContDiffAt ℝ ∞ (localized I he x) x ∧
      JetAt 3 (M * dist (Φ x) o * K) (localized I he x ∘ chart B a (dist (Φ x) o)) 0 := by
    obtain ⟨A,H,hA⟩ := hj x hx B
    have heq := Φ.injective H.center
    have hl := local_jet I he H hx hδ hM hA
    have hs := chart_inverse_smooth H.smooth (A.full 0 centers_zero) hl.smooth
    rw [heq] at hl hs
    exact ⟨hs,hl⟩
  have hs (x : E3) (hx : x ∈ Φ ⁻¹' S) :=
    (hu x hx (Classical.choice (Exponential.nonempty h C (Φ x)))).1
  refine ⟨⟨fun x hx => local_regular I he (hs x hx),
    fun x hx => ⟨_,hs x hx,local_differential I he (hs x hx),fun B => (hu x hx B).2⟩⟩,?_⟩
  intro x hx
  obtain ⟨B⟩ := Exponential.nonempty h C (Φ x)
  obtain ⟨A,H,_⟩ := hj x hx B
  have hn : 0 < dist (Φ x) o := H.scale
  exact (mean_continuous I he (hs x hx)
    (I.base _ hx x (by rw [dist_self]; exact mul_pos hδ hn))).continuousWithinAt

include h in
/-- A uniformly controlled third jet after one real-valued adjustment,
at every point of the compact region, including its boundary. -/
theorem smoothing {J : C.CurvatureTower} {r₀ : ℝ} (hd : J.Decay Φ o r₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 0 < D) :
    ∃ a K : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ K ∧
      ∀ᶠ R : ℝ in atTop, ∀ {S : Set X} (U : LengthDomain Φ S 1),
        Extension U o δ D → (∀ x ∈ S, R ≤ dist x o) →
        ∀ (F : C(U.Point,Circle)) (M : ℝ), 0 < M → Tight F M →
        ∃ (w : C(U.Point,ℝ)) (v : E3 → ℝ) (d : Stokes.Form E3),
          (∀ x, adjusted F w x = (v (Φ.symm (U.e x)) : Circle)) ∧
          Regular C Φ S o a K (M*D) v d := by
  obtain ⟨P⟩ := C.exists_endpoint h
  obtain ⟨a,ha,ha',c,hc,L,_,hj⟩ := fits h hd hδ P 3
  have he : 0 < a/100 := by positivity
  have he' : a/100 ≤ 1/4 := by linarith
  obtain ⟨K,hK,hb⟩ := uniform_local he he' hc 3 L
  obtain ⟨N,hn⟩ := eventually_atTop.1 hj
  refine ⟨a,K,ha,by linarith,hK,?_⟩
  filter_upwards [eventually_ge_atTop N] with R hR S U E hs F M hM ht
  obtain ⟨I⟩ := increments P h E hD.le F ht
  have hA (x : E3) (hx : x ∈ Φ ⁻¹' S) (B : C.Exponential Φ (Φ x)) :=
    hn _ (hR.trans (hs _ hx)) _ rfl B
  obtain ⟨hu,hv⟩ := regular I he h hδ (mul_pos hM hD)
    (a := a) (K := K) (fun x hx B => by
      obtain ⟨A,h₁,H⟩ := hA x hx B
      exact ⟨A,H,hb I h h₁ H hx hδ' (mul_pos hM hD)⟩)
  refine ⟨⟨_,hv.comp_continuous (Φ.symm.continuous.comp U.continuous)
    (fun x => by change Φ (Φ.symm (U.e x)) ∈ S; rw [Φ.apply_symm_apply]; exact x.mem)⟩,
    phase I he, differential I he,?_,hu⟩
  intro x
  rw [phase_coe,corrected,Φ.apply_symm_apply,E.left]
  rfl
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
