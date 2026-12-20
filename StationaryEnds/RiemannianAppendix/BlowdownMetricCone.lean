module

public import StationaryEnds.RiemannianAppendix.BlowdownRiccati
public import StationaryEnds.RiemannianAppendix.BlowdownRoundBand

/-!
# Riemannian cone rigidity of saturated columns

The limiting area density and the radial Ricci inequality force the
transverse shape to be the identity in the relative radial coordinate.
Integrating the first variation gives the metric cone without assuming
Jacobi data or their ordinary differential equations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Chart Completion.Coupled.Ernst

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {t : ℝ} {y : Y}
  {v w : E3 → ℝ}

namespace Column

variable (A : Column Φ o g S U y)

structure Cone : Prop where
  saturated : A.Saturated
  umbilic : ∀ t ∈ band, ∀ u, dual 0 u = 0 → shape (A.H t) 0 u = u
  zero : ∀ t ∈ band, Ric (A.H t) 0 (base 0) (base 0) = 0

theorem cone_of_saturated (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (hs : A.Saturated) (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    A.Cone := by
  have hh (t) (ht : t ∈ band) :=
    Radial.rigidity ((A.slice t ht).radial C (band_pos ht) hS) (A.mean C hS hs ht)
      (by rw [(A.slice t ht).angular_det C (band_pos ht) (hs _ ht)]; exact pow_pos (band_pos ht) _)
      ((A.slice t ht).nonnegative C (band_pos ht) hS he (base 0))
  refine ⟨hs,?_,fun t ht => (hh t ht).2.2⟩
  intro t ht u hu
  have hh' := expand u
  rw [Fin.sum_univ_three,hu,zero_smul,zero_add] at hh'
  conv_lhs => rw [← hh',map_add,map_smul,map_smul,(hh t ht).1,(hh t ht).2.1]
  exact hh'

theorem cone [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ}
    (C : MetricConnection g) (h : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (hal : AlignedNormals μ o r₀)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    A.Cone :=
  A.cone_of_saturated C hS (fun _ ht => A.area C h hg hS hal ht) he

variable {A}

lemma Cone.angular (hc : A.Cone) (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (ht : t ∈ band) {u : E3} (hu : dual 0 u = 0) :
    HasDerivAt (fun s => A.H s 0 u u) (2 / t * A.H t 0 u u) t := by
  have htp := band_pos ht
  have hr := ((A.slice t ht).radial C htp hS).self_of_nhds
  have hd := hr.deriv (base 0) u u
  rw [hr.evolution,hc.umbilic t ht _ hu] at hd
  simp only [zero_add] at hd
  let δ (s : ℝ) := s/t - 1
  have h₀ : δ t = 0 := by simp [δ,htp.ne']
  have hδ : HasDerivAt δ (1/t) t :=
    ((hasDerivAt_id' t).div_const t).sub_const 1
  have he : ∀ᶠ s in 𝓝 t, t * (1+δ s) ∈ band ∧
      δ s • base 0 ∈ (A.slice t ht).param.K :=
    hδ.continuousAt.tendsto.eventually (by rw [h₀]; exact A.radial_domain ht)
  rw [← h₀] at hd
  have hh := hd.comp t hδ
  apply HasDerivAt.congr_deriv _ (show (2 * A.H t 0 u u) * (1/t) = 2 / t * A.H t 0 u u by ring)
  apply hh.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [Function.comp_apply,A.shift hu hu ht hs.1 hs.2]
  have h : t * (1 + δ s) = s := by unfold δ; field_simp; ring
  rw [h]

lemma Cone.variation (hc : A.Cone) (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (v : E3) :
    Round.ray.Variation (fun s => A.H s 0 (transverse v) (transverse v)) := by
  intro t ht
  let u := transverse v
  have hu : dual 0 u = 0 := by simp [u,dual_zero,transverse]
  have hn : 0 ≤ A.H t 0 u u := by
    by_cases he : u = 0
    · simp [he]
    exact ((A.slice t ht).pos u he).le
  refine ⟨√(A.H t 0 u u),0,by rw [Real.sq_sqrt hn,zero_pow (by norm_num : 2 ≠ 0),add_zero],?_⟩
  refine (hc.angular C hS ht hu).congr_deriv ?_
  simp only [Round.ray,Real.sq_sqrt hn]
  ring

def Cone.rays (hc : A.Cone) (C : MetricConnection g) (hS : Tendsto S atTop atTop) :
    Rays Φ o g S U Round.ray y where
  e := A.e
  origin := A.origin
  cont := A.cont
  normal := A.normal
  H := A.H
  param t ht := (A.slice t ht).param
  bounded t ht := (A.slice t ht).bounded
  pos t ht := (A.slice t ht).pos
  area t ht := by rw [hc.saturated t ht]; simp only [Round.ray]; ring
  gauss t ht := (A.slice t ht).gauss
  unit := A.unit
  variation := hc.variation C hS
  radius t ht := (A.slice t ht).radius

end Column

end StationaryEnds.RiemannianAppendix.Blowdown
