module

public import StationaryEnds.RiemannianAppendix.BlowdownJetLimit
public import StationaryEnds.RiemannianAppendix.BlowdownTestGradient

/-!
# The Levi-Civita connection of a local metric chart

The first variation of a scaled pullback is computed along a straight
line in the chart. The cyclic combination gives the exact connection
transformation rule on every regular coordinate patch.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection ContinuousLinearMap

set_option maxSynthPendingDepth 8

variable {g H : E3 → Bil3} {F : E3 → E3} {x : E3} {s : ℝ}

lemma along_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V} (hf : DifferentiableAt ℝ f x) (a : E3) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f x a) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have h : DifferentiableAt ℝ f (x + (0:ℝ) • a) := by simpa using hf
  simpa [Function.comp_def] using (h.hasFDerivAt.comp_hasDerivAt 0 hd)

namespace Chart

abbrev Jet1 := Bil3 × (E3 →L[ℝ] Bil3)

def first (H : E3 → Bil3) (x : E3) : Jet1 := (H x,fderiv ℝ H x)

def connection (q : Jet1) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  let D := q.2
  let T := (flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearMap.comp D.flip
  let R := compL ℝ E3 (E3 →L[ℝ] ℝ) E3 q.1.inverse
  (1/2 : ℝ) • (R.comp D + R.comp D.flip - R.comp T)

lemma connection_eq (H : E3 → Bil3) : MetricConnection.christoffel H = connection ∘ first H := rfl

lemma connection_smooth {q : Jet1} (hp : ∀ v, v ≠ 0 → 0 < q.1 v v) :
    ContDiffAt ℝ ∞ connection q := by
  have hr : ContDiffAt ℝ ∞
      (fun z : Jet1 => compL ℝ E3 (E3 →L[ℝ] ℝ) E3 z.1.inverse) q :=
    (compL ℝ E3 (E3 →L[ℝ] ℝ) E3).contDiff.contDiffAt.comp q
      (((nondegenerate hp).contDiffAt_map_inverse).comp q contDiffAt_fst)
  have hd : ContDiffAt ℝ ∞ (fun z : Jet1 => z.2.flip) q :=
    (flipₗᵢ ℝ E3 E3 (E3 →L[ℝ] ℝ)).contDiff.contDiffAt.comp q contDiffAt_snd
  have ht := (show ContDiffAt ℝ ∞
      (fun _ : Jet1 => (flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearMap) q from
    contDiffAt_const).clm_comp hd
  exact (show ContDiffAt ℝ ∞ (fun _ => (1/2:ℝ)) q from contDiffAt_const).smul (((hr.clm_comp contDiffAt_snd).add (hr.clm_comp hd)).sub
    (hr.clm_comp ht))

lemma smooth (hp : ∀ v, v ≠ 0 → 0 < H x v v) (h : ContDiffAt ℝ ∞ H x) :
    ContDiffAt ℝ ∞ (MetricConnection.christoffel H) x :=
  (connection_smooth (q := first H x) hp).comp x
    (h.prodMk (h.fderiv_right (m := ∞) (by simp)))

lemma koszul (hp : ∀ v, v ≠ 0 → 0 < H x v v) (a b c : E3) :
    2 * H x (MetricConnection.christoffel H x a b) c =
      fderiv ℝ H x a b c + fderiv ℝ H x b a c - fderiv ℝ H x c a b := by
  rw [christoffel_apply,map_smul,map_sub,map_add]
  simp only [(nondegenerate hp).self_apply_inverse, smul_apply, sub_apply, add_apply,
    smul_eq_mul,flip_apply]
  ring

lemma pull_positive (C : MetricConnection g) (hs : 0 < s) (hr : RegularAt F x) :
    ∀ v, v ≠ 0 → 0 < scaledPullback g s F x v v := by
  intro v hv
  rw [scaledPullback_apply]
  exact mul_pos (by positivity) (C.pos _ _ (fun h => hv (hr.2 (h.trans (map_zero _).symm))))

def second (C : MetricConnection g) (F : E3 → E3) (x a b : E3) :=
  fderiv ℝ (fderiv ℝ F) x a b +
    C.Γ (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)

lemma second_symm (C : MetricConnection g) (hr : RegularAt F x) (a b : E3) :
    second C F x a b = second C F x b a := by
  rw [second,second,(hr.1.isSymmSndFDerivAt (by simp)).eq a b,C.torsion]

lemma tangent_deriv (hr : RegularAt F x) (a b : E3) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • a) b)
      (fderiv ℝ (fderiv ℝ F) x a b) 0 := by
  have hd := along_at ((hr.1.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)) a
  simpa using hd.clm_apply (hasDerivAt_const _ b)

lemma pull_deriv (C : MetricConnection g) (hr : RegularAt F x) (s : ℝ) (a b c : E3) :
    fderiv ℝ (scaledPullback g s F) x a b c =
      (s ^ 2)⁻¹ * (g (F x) (second C F x a b) (fderiv ℝ F x c) +
        g (F x) (fderiv ℝ F x b) (second C F x a c)) := by
  have hd := along_at ((smooth_pullback (S := s) C.smooth hr.1).differentiableAt (by simp)) a
  have hl := (hd.clm_apply (hasDerivAt_const _ b)).clm_apply (hasDerivAt_const _ c)
  have hh := (C.product_rule (along_at (hr.1.differentiableAt (by simp)) a)
    (tangent_deriv hr a b) (tangent_deriv hr a c)).const_mul ((s^2)⁻¹)
  simp only [map_zero,add_zero,zero_smul,scaledPullback_apply] at hl hh
  exact hl.unique hh

theorem transform (C : MetricConnection g) (hs : 0 < s) (hr : RegularAt F x) (a b : E3) :
    fderiv ℝ F x (MetricConnection.christoffel (scaledPullback g s F) x a b) =
      second C F x a b := by
  have hsurj : Function.Surjective (fderiv ℝ F x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hr.2
  apply C.ext_vec (F x)
  intro v
  obtain ⟨c,hc⟩ := hsurj v
  change fderiv ℝ F x c = v at hc
  rw [← hc]
  have hh := koszul (pull_positive C hs hr) a b c
  rw [scaledPullback_apply,pull_deriv C hr,pull_deriv C hr,pull_deriv C hr,
    second_symm C hr b a,second_symm C hr c a,second_symm C hr c b,
    C.symm _ (second C F x a c)] at hh
  field_simp at hh
  linarith

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
