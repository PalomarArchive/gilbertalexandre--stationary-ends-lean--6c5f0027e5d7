module

public import StationaryEnds.RiemannianAppendix.SpinCurvature
public import StationaryEnds.RiemannianAppendix.SpinCoarea

/-!
# Curvature in the physical metric

The weighted transgression has a C¹ extension over the entire
piece because its scalar weight vanishes near every inactive point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface

variable {S : Set E3} {R : Ramp} {f u : E3 → ℝ} {D : Stokes.Form E3}
    {g : E3 → Bil3} (C : MetricConnection g) {x : E3}

def phaseNormal (D : Stokes.Form E3) (x : E3) :=
  normal ((InnerProductSpace.toDual ℝ E3).symm (D x))

def Active (S : Set E3) (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) :=
  ∀ x ∈ S, R.active (f x) → D x ≠ 0

def correction (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) (x a b : E3) :=
  Stokes.skew (R.weight f D x) (Surface.transgression C (phaseNormal D) x) a b

def divergence (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) (x : E3) :=
  cyclic (correction C R f D) x (ev 0) (ev 1) (ev 2)

def integrand (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) (x : E3) :=
  R.bulk f (phaseNormal D) x - divergence C R f D x

lemma SmoothPhase.closed (hf : SmoothPhase S f D) (x : E3) (hx : x ∈ S) :
    Stokes.ClosedAt D x := by
  obtain ⟨u,hu,he⟩ := hf x hx
  have hd : D =ᶠ[𝓝 x] fderiv ℝ u := he.mono fun _ h => h.2.symm
  refine ⟨(hu.fderiv_right (by simp)).congr_of_eventuallyEq hd,?_⟩
  rw [hd.fderiv_eq]
  exact (hu.isSymmSndFDerivAt (by simp)).eq

lemma SmoothPhase.smoothAt (hf : SmoothPhase S f D) (x : E3) (hx : x ∈ S) :
    Stokes.SmoothAt (fun y => (f y : Circle)) x := by
  obtain ⟨u,hu,he⟩ := hf x hx
  exact ⟨u,hu.of_le (by simp),he.mono fun _ h => h.1.symm⟩

lemma SmoothPhase.continuous_form (hf : SmoothPhase S f D) :
    ContinuousOn D S :=
  fun x hx => (hf.closed x hx).1.continuousAt.continuousWithinAt

lemma Representative.germ (h : Representative D x u) :
    phaseNormal D =ᶠ[𝓝 x] Surface.normal u :=
  h.2.mono fun _ he =>
    congrArg (fun A => normal ((InnerProductSpace.toDual ℝ E3).symm A)) he.symm

lemma Representative.ne (h : Representative D x u) (hd : D x ≠ 0) : fderiv ℝ u x ≠ 0 :=
  h.2.self_of_nhds.trans_ne hd

lemma SmoothPhase.representative (hf : SmoothPhase S f D) (x : E3) (hx : x ∈ S) :
    ∃ u, Representative D x u ∧ ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle) := by
  obtain ⟨u,hu,he⟩ := hf x hx
  exact ⟨u,⟨hu,he.mono fun _ h => h.2⟩,he.mono fun _ h => h.1⟩

lemma SmoothPhase.normal (hf : SmoothPhase S f D) (hx : x ∈ S) (hd : D x ≠ 0) :
    ContDiffAt ℝ ∞ (phaseNormal D) x ∧ ∀ᶠ y in 𝓝 x, ‖phaseNormal D y‖ = 1 := by
  obtain ⟨u,hu,_⟩ := hf.representative _ hx
  exact ⟨(Surface.normal_smooth hu.1 (hu.ne hd)).congr_of_eventuallyEq hu.germ,
    (hu.germ.and (unit_near hu.1 (hu.ne hd))).mono fun _ h => by rw [h.1,h.2]⟩

lemma Active.axis (h : Active S R f D) (hf : SmoothPhase S f D) :
    Axis S R f (phaseNormal D) :=
  ⟨fun _ hx ha => (hf.normal hx (h _ hx ha)).1.of_le (by simp),
    fun _ hx ha => (hf.normal hx (h _ hx ha)).2⟩

lemma transgression_congr {N N' : E3 → E3} (he : N =ᶠ[𝓝 x] N') :
    Surface.transgression C N =ᶠ[𝓝 x] Surface.transgression C N' := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  have h (c : E3) : reference N c =ᶠ[𝓝 y] reference N' c := by
    filter_upwards [hy] with z hz
    simp [reference,Surface.project,hz]
  have hh {g : E3 → Bil3} (C : MetricConnection g) (A B : Surface.Frame) (hAB : A =ᶠ[𝓝 y] B) :
      connection C A y = connection C B y := by
    have hs : second A =ᶠ[𝓝 y] second B := hAB.mono fun _ he => congrArg Prod.snd he
    simp only [connection,first,hAB.self_of_nhds,MetricConnection.covD,
      hs.fderiv_eq,hs.self_of_nhds]
  rw [Surface.transgression,Surface.transgression,hy.self_of_nhds]
  unfold difference
  simp only [Pi.sub_apply]
  congr 1
  · exact hh C _ _ ((h _).mono fun _ he => congrArg (Surface.polar _) he)
  · exact hh Blowdown.Round.flatConn _ _ (h _)

lemma correction_germ (R : Ramp) (hu : Representative D x u)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle)) :
    correction C R f D =ᶠ[𝓝 x] wedge (R.degree ∘ u)
      (fun y v => Surface.transgression C (Surface.normal u) y v) := by
  filter_upwards [R.weight_germ hu.1 (he.and hu.2),transgression_congr C hu.germ]
    with y hy ht
  funext a b
  rw [correction,hy,ht]
  rfl

lemma correction_alternating (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) (x : E3) :
    Alternating (correction C R f D x) := by
  apply alternating_of
  · intro a b c; simp [correction,Stokes.skew]; ring
  · intro r a b; simp [correction,Stokes.skew]; ring
  · intro a b; unfold correction Stokes.skew; ring

lemma Ramp.off {t : ℝ} (h : ¬ R.active t) : deriv R.degree t = 0 := by
  rcases R.cases t with ⟨_,_,ha,_⟩ | hr
  · exact False.elim (h ha.self_of_nhds.1)
  exact R.return_zero hr

lemma correction_zero (hu : Representative D x u)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle))
    (ha : ¬ R.active (f x)) :
    correction C R f D =ᶠ[𝓝 x] fun _ _ _ => 0 := by
  rcases R.support hu.1.continuousAt with h | hz
  · exact False.elim (ha ((R.active_of_circle he.self_of_nhds).mpr h))
  filter_upwards [correction_germ C R hu he,hz] with y hy h
  rw [hy]
  funext a b
  simp [wedge,h]

lemma correction_regular (h : Active S R f D) (hf : SmoothPhase S f D)
    (hx : x ∈ S) (v w : E3) :
    ContDiffAt ℝ 1 (fun y => correction C R f D y v w) x := by
  obtain ⟨u,hu,he⟩ := hf.representative x hx
  have hg := correction_germ C R hu he
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hg.mono fun _ h =>
    congrArg (fun T => T v w) h)
  apply R.wedge_smooth (hu.1.of_le (by simp))
  intro ha a
  have hd := hu.ne (h _ hx ((R.active_of_circle he.self_of_nhds).mpr ha))
  exact ((transgression_regular C (Surface.normal_smooth hu.1 hd)
    (unit_near hu.1 hd)).of_le (by simp)).clm_apply contDiffAt_const

lemma divergence_integrable (h : Active S R f D) (hf : SmoothPhase S f D)
    (hS : IsCompact S) : IntegrableOn (divergence C R f D) S := by
  have hc (a b c : E3) :
      ContinuousOn (fun x => fderiv ℝ (fun y => correction C R f D y a b) x c) S :=
    fun _ hx => (((correction_regular C h hf hx a b).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  exact (((hc _ _ _).add (hc _ _ _)).add (hc _ _ _)).integrableOn_compact hS

lemma integrand_integrable (h : Active S R f D) (hf : SmoothPhase S f D)
    (hS : IsCompact S) : IntegrableOn (integrand C R f D) S :=
  ((h.axis hf).bulk_integrable hf hS).sub (divergence_integrable C h hf hS)

lemma cyclic_germ {V W : E3 → E3 → E3 → ℝ} (he : V =ᶠ[𝓝 x] W) (a b c : E3) :
    cyclic V x a b c = cyclic W x a b c := by
  have hh (u v : E3) : (fun y => V y u v) =ᶠ[𝓝 x] fun y => W y u v :=
    he.mono fun _ h => congrArg (fun L => L u v) h
  simp only [cyclic,(hh _ _).fderiv_eq]

lemma divergence_point (R : Ramp) (hu : Representative D x u)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle)) (hd : D x ≠ 0) :
    divergence C R f D x = -(deriv R.degree (f x) * ‖fderiv ℝ u x‖ *
      Surface.curl (Surface.normal u) (Surface.transgression C (Surface.normal u)) x) := by
  let A := Surface.transgression C (Surface.normal u)
  have ha : DifferentiableAt ℝ A x :=
    (transgression_regular C (Surface.normal_smooth hu.1 (hu.ne hd))
      (unit_near hu.1 (hu.ne hd))).differentiableAt (by simp)
  have hA (v : E3) : DifferentiableAt ℝ (fun y => A y v) x :=
    ha.clm_apply (differentiableAt_const _)
  have ht := R.degree_smooth.differentiable (by simp) (u x)
  have hh : ContDiffAt ℝ 2 (R.degree ∘ u) x :=
    (R.degree_smooth.contDiffAt.comp x hu.1).of_le (by simp)
  rw [divergence,cyclic_germ (correction_germ C R hu he),
    wedge_derivative (A := fun y v => A y v) hh hA,
    (ht.hasDerivAt.comp_hasFDerivAt x (hu.1.differentiableAt (by simp)).hasFDerivAt).fderiv,
    R.deriv_of_circle he.self_of_nhds]
  simp only [form_curl ha,smul_apply,smul_eq_mul,Surface.curl,normal_coord (hu.ne hd),A]
  ring

lemma wedgeArea_germ {N N' : E3 → E3} (hf : N =ᶠ[𝓝 x] N') (f : E3 → ℝ) (u v w : E3) :
    wedgeArea f N x u v w = wedgeArea f N' x u v w := by
  simp only [wedgeArea,omega,hf.fderiv_eq,hf.self_of_nhds]

theorem integrand_point (h : Active S R f D) (hf : SmoothPhase S f D)
    (hx : x ∈ S) (hu : Representative D x u)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle)) (hd : D x ≠ 0) :
    integrand C R f D x =
      deriv R.degree (f x) * (Blowdown.density (g x) * √(C.gradientSq u x) *
        C.levelCurvature u x) := by
  have hh := hu.1.differentiableAt (by simp)
  rw [integrand,(h.axis hf).bulk_germ hx hh he,wedgeArea_germ hu.germ,
    Ramp.wedgeArea_comp hh (R.degree_smooth.differentiable (by simp) _),
    divergence_point C R hu he hd,R.deriv_of_circle he.self_of_nhds,
    ← coarea_density C (hu.ne hd)]
  linear_combination deriv R.degree (u x) * angle_point C hu.1 (hu.ne hd)

theorem integrand_off (h : Active S R f D) (hf : SmoothPhase S f D)
    (hx : x ∈ S) (ha : ¬ R.active (f x)) : integrand C R f D x = 0 := by
  obtain ⟨u,hu,he⟩ := hf.representative x hx
  have hh := hu.1.differentiableAt (by simp)
  rw [integrand,(h.axis hf).bulk_germ hx hh he,
    Ramp.wedgeArea_comp hh (R.degree_smooth.differentiable (by simp) _),
    ← R.deriv_of_circle he.self_of_nhds,Ramp.off ha,zero_mul,divergence,
    cyclic_germ (correction_zero C hu he ha)]
  simp [cyclic]

theorem integrand_bound {W : E3 → ℝ} (h : Active S R f D) (hf : SmoothPhase S f D)
    (hW : BulkBound C S D W) (hx : x ∈ S) (ha : R.active (f x)) :
    |integrand C R f D x| ≤ |deriv R.degree (f x)| * W x := by
  obtain ⟨u,hu,he⟩ := hf.representative x hx
  have hd := h _ hx ha
  rw [integrand_point C h hf hx hu he hd,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ Blowdown.density (g x) * √(C.gradientSq u x) by
      unfold Blowdown.density
      positivity)]
  exact mul_le_mul_of_nonneg_left (hW _ hx hd _ hu) (abs_nonneg _)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
