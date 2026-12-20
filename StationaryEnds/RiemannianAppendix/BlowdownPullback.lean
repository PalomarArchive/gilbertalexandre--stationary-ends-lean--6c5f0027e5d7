module

public import StationaryEnds.RiemannianAppendix.BlowdownInterpolation

/-!
# Bounds for pullback metrics under local changes of coordinates

When convergence is given in separate normal disks, one may develop
the polar coordinates first and estimate the resulting pullback on
any compact subannulus. The bounds transferred here concern metrics,
without a bound on the size of the physical chart derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {g : E3 → Bil3} {S : ℕ → ℝ} {F G : ℕ → E3 → E3} {a : E3 → E3} {x : E3}

def composeForm (B : E3 → Bil3) (a : E3 → E3) (x : E3) :=
  (B (a x)).bilinearComp (fderiv ℝ a x) (fderiv ℝ a x)

theorem bounded_form {B : ℕ → E3 → Bil3} (hb : BoundedJets B (a x))
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) :
    BoundedJets (fun n => composeForm (B n) a) x := by
  let rev : Bil3 →L[ℝ] Bil3 :=
    (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (BoundedJets.fixed ha).deriv
  have h₁ := (hb.comp ha).compose_linear hd
  have h₂ := (BoundedJets.left (F := Bil3) (G := Bil3) rev h₁).compose_linear hd
  exact BoundedJets.left (F := Bil3) (G := Bil3) rev h₂

lemma compose_identity (g : E3 → Bil3) {s : ℝ} {L : E3 → E3}
    (hL : DifferentiableAt ℝ L (a x)) (ha : DifferentiableAt ℝ a x) :
    scaledPullback g s (L ∘ a) x = composeForm (scaledPullback g s L) a x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [scaledPullback_apply,composeForm,ContinuousLinearMap.bilinearComp_apply,
    scaledPullback_apply,fderiv_comp _ hL ha]
  rfl

theorem local_lift
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y)
    (hs : ∀ᶠ p in around x, F p.1 =ᶠ[𝓝 p.2] G p.1 ∘ a)
    (hm : ∀ᶠ p in around (a x), ContDiffAt ℝ ∞ (G p.1) p.2)
    (hb : BoundedJets (fun n => scaledPullback g (S n) (G n)) (a x)) :
    (∀ᶠ p in around x, ContDiffAt ℝ ∞ (F p.1) p.2) ∧
    BoundedJets (fun n => scaledPullback g (S n) (F n)) x := by
  have ht : Tendsto (fun p : ℕ × E3 => (p.1,a p.2)) (around x) (around (a x)) :=
    tendsto_fst.prodMk (ha.self_of_nhds.continuousAt.tendsto.comp tendsto_snd)
  have h₁ : ∀ᶠ p in around x, ContDiffAt ℝ ∞ (G p.1) (a p.2) := ht.eventually hm
  have h₂ : ∀ᶠ p in around x, ContDiffAt ℝ ∞ a p.2 := tendsto_snd.eventually ha
  constructor
  · filter_upwards [h₁,h₂,hs] with p hp hq hr
    exact (hp.comp _ hq).congr_of_eventuallyEq hr
  · apply (bounded_form hb ha).congr
    filter_upwards [h₁,h₂,hs] with p hp hq hr
    have hf := ((hp.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp))
    have hg := ((hq.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp))
    filter_upwards [hq.continuousAt.tendsto.eventually hf,hg,hr.eventuallyEq_nhds]
      with u hu hv hw
    rw [← compose_identity g (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)),
      scaledPullback,scaledPullback,hw.eq_of_nhds,hw.fderiv_eq]

variable {H : E3 → Bil3}

def Parametrization.bounded (P : Parametrization g S G H) :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ P.K,
    ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (G n)) y‖ ≤ C

theorem Parametrization.bounded.lift {P : Parametrization g S G H} (hb : P.bounded)
    (hg : ContDiff ℝ ∞ g) (ha₀ : a x = 0)
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y)
    (he : ∀ᶠ y in 𝓝 x, ∀ n, F n y = G n (a y)) :
    (∀ᶠ p in around x, ContDiffAt ℝ ∞ (F p.1) p.2) ∧
    BoundedJets (fun n => scaledPullback g (S n) (F n)) x := by
  have hK : ∀ᶠ p in around (a x), p.2 ∈ P.K := by
    rw [ha₀]
    exact tendsto_snd.eventually (eventually_mem_set.mpr P.center)
  have hm : ∀ᶠ p in around (a x), ContDiffAt ℝ ∞ (G p.1) p.2 :=
    ((tendsto_fst.eventually P.maps).and hK).mono fun p hp => hp.1 _ hp.2
  apply local_lift ha _ hm
  · refine BoundedJets.of_orders (hm.mono fun p hp => smooth_pullback hg hp) fun j => ?_
    obtain ⟨C,hC⟩ := hb j
    exact ⟨C,((tendsto_fst.eventually hC).and hK).mono fun _ hp => hp.1 _ hp.2⟩
  · filter_upwards [tendsto_snd.eventually he.eventually_nhds] with p hp
    exact hp.mono fun _ hh => hh p.1

end StationaryEnds.RiemannianAppendix.Blowdown
