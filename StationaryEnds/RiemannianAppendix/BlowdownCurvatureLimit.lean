module

public import StationaryEnds.RiemannianAppendix.BlowdownCurvature

/-!
# Curvature continuity from order-zero convergence and jet bounds

The connection depends smoothly on the metric and its first derivative
near every positive form. The chain rule and convergence of the second
jets give convergence of the full curvature along moving centers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open MetricConnection

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1600000

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter (ℕ × E3)}

lemma apply_limit {f : ℕ × E3 → V →L[ℝ] W} {v : ℕ × E3 → V}
    {L : V →L[ℝ] W} {a : V} (hf : Tendsto f l (𝓝 L)) (hv : Tendsto v l (𝓝 a)) :
    Tendsto (fun p => f p (v p)) l (𝓝 (L a)) :=
  ((show Continuous (fun p : (V →L[ℝ] W) × V => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).tendsto _).comp (hf.prodMk_nhds hv)

lemma comp_limit {f : ℕ × E3 → W →L[ℝ] Z} {v : ℕ × E3 → V →L[ℝ] W}
    {L : W →L[ℝ] Z} {a : V →L[ℝ] W} (hf : Tendsto f l (𝓝 L)) (hv : Tendsto v l (𝓝 a)) :
    Tendsto (fun p => (f p).comp (v p)) l (𝓝 (L.comp a)) :=
  ((show Continuous (fun p : (W →L[ℝ] Z) × (V →L[ℝ] W) => p.1.comp p.2) from
    continuous_fst.clm_comp continuous_snd).tendsto _).comp (hf.prodMk_nhds hv)

namespace Chart

variable {f : ℕ → E3 → Bil3} {H : E3 → Bil3} {U : Set E3} {x : E3}
    (h : JetLimit f H U) (hx : x ∈ U) (hp : ∀ a, a ≠ 0 → 0 < H x a a)

lemma first_differentiable (H : E3 → Bil3) (h : ContDiffAt ℝ ∞ H x) :
    DifferentiableAt ℝ (first H) x :=
  (h.differentiableAt (by simp)).prodMk
    ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))

lemma first_deriv (H : E3 → Bil3) (h : ContDiffAt ℝ ∞ H x) :
    fderiv ℝ (first H) x = (fderiv ℝ H x).prod (fderiv ℝ (fderiv ℝ H) x) :=
  (h.differentiableAt (by simp)).fderiv_prodMk
    ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))

include h hx

lemma first_limit : Tendsto (fun p => first (f p.1) p.2) (around x) (𝓝 (first H x)) :=
  (h.tendsto hx).prodMk_nhds (h.deriv.tendsto hx)

lemma first_deriv_limit : Tendsto (fun p => fderiv ℝ (first (f p.1)) p.2)
    (around x) (𝓝 (fderiv ℝ (first H) x)) := by
  rw [first_deriv _ (h.smooth.contDiffAt (h.domain.mem_nhds hx))]
  let L := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E3) (F := Bil3) (G := E3 →L[ℝ] Bil3) ℝ
  apply ((L.continuous.tendsto _).comp
    ((h.deriv.tendsto hx).prodMk_nhds (h.deriv.deriv.tendsto hx))).congr'
  filter_upwards [(h.bounded x hx).smooth] with p hs
  exact (first_deriv (f p.1) hs).symm

include hp

lemma gamma_limit : Tendsto (fun p => MetricConnection.christoffel (f p.1) p.2)
    (around x) (𝓝 (MetricConnection.christoffel H x)) := by
  simp only [connection_eq,Function.comp_apply]
  exact (connection_smooth (q := first H x) hp).continuousAt.tendsto.comp (first_limit h hx)

lemma gamma_deriv_limit :
    Tendsto (fun p => fderiv ℝ (MetricConnection.christoffel (f p.1)) p.2) (around x)
      (𝓝 (fderiv ℝ (MetricConnection.christoffel H) x)) := by
  have hs := connection_smooth (q := first H x) hp
  have ht := first_limit h hx
  have hd := hs.continuousAt_fderiv (by simp)
  rw [connection_eq,fderiv_comp _ (hs.differentiableAt (by simp))
    (first_differentiable _ (h.smooth.contDiffAt (h.domain.mem_nhds hx)))]
  apply (comp_limit (hd.tendsto.comp ht) (first_deriv_limit h hx)).congr'
  have hv := (hs.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [ht.eventually hv,(h.bounded x hx).smooth] with p hm hn
  exact (fderiv_comp _ (hm.differentiableAt (by simp)) (first_differentiable _ hn)).symm

lemma R_limit {a b c : ℕ × E3 → E3} {u v w : E3}
    (ha : Tendsto a (around x) (𝓝 u)) (hb : Tendsto b (around x) (𝓝 v))
    (hc : Tendsto c (around x) (𝓝 w)) :
    Tendsto (fun p => R (f p.1) p.2 (a p) (b p) (c p)) (around x) (𝓝 (R H x u v w)) := by
  have hΓ := gamma_limit h hx hp
  have hD := gamma_deriv_limit h hx hp
  have h₁ := apply_limit (apply_limit (apply_limit hD ha) hb) hc
  have h₂ := apply_limit (apply_limit (apply_limit hD hb) ha) hc
  have h₃ := apply_limit (apply_limit hΓ ha) (apply_limit (apply_limit hΓ hb) hc)
  have h₄ := apply_limit (apply_limit hΓ hb) (apply_limit (apply_limit hΓ ha) hc)
  exact ((h₁.sub h₂).add h₃).sub h₄

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
