module

public import StationaryEnds.RiemannianAppendix.BlowdownPhysicalBand
public import StationaryEnds.RiemannianAppendix.LeviCivita

/-!
# Convergence of the radial test gradients

For the physical cutoff, the gradient in inverse metric coordinates
converges to a radial vector thanks to the Gauss lemma. The Ricci
contraction in these coordinates carries the fourth power of scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst

variable {g : E3 → Bil3} {F : E3 → E3} {f : E3 → ℝ} {u : E3}

def raised (H : Bil3) (χ : E3 →L[ℝ] ℝ) := H.inverse χ

lemma raised_pair {H : Bil3} (hp : ∀ z, z ≠ 0 → 0 < H z z)
    (χ : E3 →L[ℝ] ℝ) (v : E3) : H (raised H χ) v = χ v := by
  exact DFunLike.congr_fun ((nondegenerate hp).self_apply_inverse χ) v

lemma raised_limit {ι : Type*} {l : Filter ι} {A : ι → Bil3} {D : ι → E3 →L[ℝ] ℝ}
    {H : Bil3} {χ : E3 →L[ℝ] ℝ} (hp : ∀ z, z ≠ 0 → 0 < H z z)
    (ha : Tendsto A l (𝓝 H)) (hd : Tendsto D l (𝓝 χ)) :
    Tendsto (fun i => raised (A i) (D i)) l (𝓝 (raised H χ)) := by
  have he := (nondegenerate hp).contDiffAt_map_inverse (n := ∞)
  have hh : Continuous (fun q : ((E3 →L[ℝ] ℝ) →L[ℝ] E3) × (E3 →L[ℝ] ℝ) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hh.tendsto (H.inverse,χ)).comp
    ((he.continuousAt.tendsto.comp ha).prodMk_nhds hd)

lemma raised_pullback (C : MetricConnection g) {s : ℝ} (hs : 0 < s)
    (hr : RegularAt F u) (hf : DifferentiableAt ℝ f (F u)) :
    fderiv ℝ F u (raised (scaledPullback g s F u) (fderiv ℝ (f ∘ F) u)) =
      s^2 • C.gradient f (F u) := by
  have hp : ∀ z, z ≠ 0 → 0 < scaledPullback g s F u z z := by
    intro z hz
    rw [scaledPullback_apply]
    exact mul_pos (by positivity) (C.pos _ _ (fun h => hz (hr.2 (h.trans (map_zero _).symm))))
  have hsurj : Function.Surjective (fderiv ℝ F u).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hr.2
  apply C.ext_vec
  intro v
  obtain ⟨w,hw⟩ := hsurj v
  change fderiv ℝ F u w = v at hw
  rw [← hw,map_smul,smul_apply,smul_eq_mul,C.gradient_pair]
  have h := raised_pair hp (fderiv ℝ (f ∘ F) u) w
  rw [scaledPullback_apply] at h
  conv_rhs at h =>
    rw [fderiv_comp _ hf (hr.1.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  field_simp at h
  exact h

lemma radialBump_transverse (t : ℝ) (v : E3) :
    fderiv ℝ (radialBump t) 0 (transverse v) = 0 := by
  have h : HasDerivAt (fun r : ℝ => r • transverse v) (transverse v) (0:ℝ) := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (transverse v)
  have hd := (((radialBump_smooth t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have he : radialBump t ∘ (fun r : ℝ => r • transverse v) = fun _ => bump t := by
    ext r
    simp [radialBump,transverse]
  rw [he,zero_smul] at hd
  exact hd.unique (hasDerivAt_const _ _)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : E3 ≃ₜ X} {o : X}
  {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {D : RadialJacobi} {t : ℝ} {y : Y}

namespace Gaussian

variable (A : Gaussian Φ o g S U D t y)

lemma symmetric (C : MetricConnection g) (v w : E3) : A.H 0 v w = A.H 0 w v := by
  have : (around 0).NeBot := by unfold around; infer_instance
  have hc (v w : E3) : Continuous (fun H : Bil3 => H v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have h := A.param.metric_limit C.smooth
  refine tendsto_nhds_unique_of_eventuallyEq (((hc v w).tendsto _).comp h)
    (((hc w v).tendsto _).comp h) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,scaledPullback_apply]
  rw [C.symm]

lemma project (C : MetricConnection g) (v : E3) :
    A.H 0 v (transverse v) = A.H 0 (transverse v) (transverse v) := by
  have hz := mem_of_mem_nhds A.param.center
  have hh := A.gauss _ hz (v - transverse v)
  have he : transverse (v - transverse v) = 0 := by simp [transverse]
  have hs : (split (v - transverse v)).1 = (split v).1 := by simp [transverse]
  rw [he,hs,map_zero,map_sub (A.H 0),sub_apply,map_sub,map_sub,A.symmetric C (transverse v)] at hh
  linarith [A.gauss _ hz v]

def testVector (t : ℝ) (H : Bil3) (x : E3) : E3 :=
  raised H (fderiv ℝ (radialBump t) x)

lemma test_radial (C : MetricConnection g) :
    transverse (testVector t (A.H 0) 0) = 0 := by
  let v := testVector t (A.H 0) 0
  have h : A.H 0 v (transverse v) = 0 :=
    (raised_pair A.pos _ _).trans (radialBump_transverse t v)
  by_contra hn
  exact (A.pos _ hn).ne' ((A.project C v).symm.trans h)

def scaledTest (g : E3 → Bil3) (S : ℕ → ℝ) (T : ℕ → E3 → E3) (t : ℝ) (p : ℕ × E3) :=
  testVector t (scaledPullback g (S p.1) (T p.1) p.2) p.2

lemma test_limit (hg : ContDiff ℝ ∞ g) :
    Tendsto (scaledTest g S (fun n => U n ∘ normalMap t A.e) t) (around 0)
      (𝓝 (testVector t (A.H 0) 0)) := by
  exact raised_limit A.pos (A.param.metric_limit hg)
    (((radialBump_smooth t).continuous_fderiv (by simp)).continuousAt.tendsto.comp tendsto_snd)

lemma ricci_scale (C : MetricConnection g) (x v : E3) (s : ℝ) :
    C.ricci x (s^2 • v) = s^4 * C.ricci x v := by
  rw [← C.ricciPair_self,← C.ricciPair_self,C.ricciPair_expansion,
    C.ricciPair_expansion x v v]
  simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma test_ricci [Nonempty Y] (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (ht : t ∈ middle) (hi : ∀ᶠ n in atTop, InjOn (U n) (cylinder radii Y)) :
    let T := fun n => U n ∘ normalMap t A.e
    ∀ᶠ p in around 0, C.ricci (T p.1 p.2)
        (fderiv ℝ (T p.1) p.2 (scaledTest g S T t p)) =
      S p.1^4 * C.ricci (T p.1 p.2) (C.gradient (cut (U p.1)) (T p.1 p.2)) := by
  intro T
  filter_upwards [A.cut_local ht hi,A.transfer_regular C.smooth hS,
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop (0:ℝ)))] with p he hr hs
  have hf := smooth_from_comp hr ((radialBump_smooth t).contDiffAt.congr_of_eventuallyEq he)
  have hh := raised_pullback C hs hr (hf.differentiableAt (by simp))
  rw [he.fderiv_eq] at hh
  rw [← ricci_scale,← hh]
  rfl

end Gaussian

end StationaryEnds.RiemannianAppendix.Blowdown
