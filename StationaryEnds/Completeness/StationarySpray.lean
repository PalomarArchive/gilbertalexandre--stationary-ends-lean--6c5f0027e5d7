module

public import StationaryEnds.RiemannianAppendix.LeviCivita
public import StationaryEnds.RiemannianAppendix.SmoothFlow
public import StationaryEnds.RiemannianAppendix.CompleteSpray

/-!
# Stationary product metric and affine spray

The metric in the variables time and spatial position acts by
the stationary line element. Positivity of both the lapse squared
and the orbit metric gives nondegeneracy and a smooth spray.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap


abbrev Event := ℝ × E3
abbrev State := Event × Event
abbrev Form := E3 → E3 →L[ℝ] ℝ
abbrev Bil := Event →L[ℝ] Event →L[ℝ] ℝ

def clock (A : Form) (x : Event) : Event →L[ℝ] ℝ :=
  fst ℝ ℝ E3 + (A x.2).comp (snd ℝ ℝ E3)

lemma clock_apply (A : Form) (x u : Event) : clock A x u = u.1 + A x.2 u.2 := rfl

def rest (g : E3 → Bil3) (v : E3 → ℝ) (x : E3) : Bil3 := (v x)⁻¹ • g x

def metric (g : E3 → Bil3) (v : E3 → ℝ) (A : Form) (x : Event) : Bil :=
  let S := snd ℝ ℝ E3
  (-v x.2) • ((clock A x).smulRight (clock A x)) +
    (((rest g v x.2).comp S).flip.comp S).flip

lemma metric_apply (g : E3 → Bil3) (v : E3 → ℝ) (A : Form) (x u w : Event) :
    metric g v A x u w = -v x.2 * (clock A x u * clock A x w) + rest g v x.2 u.2 w.2 := rfl

structure Field (g : E3 → Bil3) (v : E3 → ℝ) (A : Form) where
  C : MetricConnection g
  norm : ContDiff ℝ ∞ v
  lapse : ∀ x, 0 < v x
  shift : ContDiff ℝ ∞ A

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)

include S in
theorem Field.smooth_rest : ContDiff ℝ ∞ (rest g v) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro w
  exact (S.norm.inv (fun x => (S.lapse x).ne')).mul
    ((S.C.smooth.clm_apply contDiff_const).clm_apply contDiff_const)

def Field.restConnection : MetricConnection (rest g v) :=
  leviCivita S.smooth_rest
    (fun x a b => by simp only [rest,smul_apply,S.C.symm x a b])
    (fun x a ha => mul_pos (inv_pos.mpr (S.lapse x)) (S.C.pos x a ha))

include S in
theorem Field.smooth_metric : ContDiff ℝ ∞ (metric g v A) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [metric_apply,clock_apply]
  have h (a : Event) : ContDiff ℝ ∞ (fun x : Event => a.1 + A x.2 a.2) :=
    contDiff_const.add ((S.shift.comp contDiff_snd).clm_apply contDiff_const)
  exact ((S.norm.comp contDiff_snd).neg.mul ((h u).mul (h w))).add
    (((S.smooth_rest.comp contDiff_snd).clm_apply contDiff_const).clm_apply contDiff_const)

def time : Event := (1,0)

lemma time_pair (g : E3 → Bil3) (v : E3 → ℝ) (A : Form) (x u : Event) :
    metric g v A x u time = -v x.2 * clock A x u := by
  simp [metric_apply,clock_apply,time]

include S in
theorem Field.symm (x u w : Event) :
    metric g v A x u w = metric g v A x w u := by
  rw [metric_apply,metric_apply,mul_comm (clock A x u),S.restConnection.symm]

include S in
theorem Field.invertible (x : Event) : (metric g v A x).IsInvertible := by
  let B := metric g v A x
  have hk (u : Event) (hu : B u = 0) : u = 0 := by
    have hz : clock A x u = 0 := by
      have h := time_pair g v A x u
      change B u time = _ at h
      rw [hu,zero_apply] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (S.lapse _).ne')
    have hg : rest g v x.2 u.2 u.2 = 0 := by
      have h := metric_apply g v A x u u
      change B u u = _ at h
      rw [hu,zero_apply,hz,mul_zero,mul_zero,zero_add] at h
      exact h.symm
    have hu₂ : u.2 = 0 := by
      by_contra hn
      exact (S.restConnection.pos x.2 u.2 hn).ne' hg
    exact Prod.ext (by simpa [clock_apply,hu₂] using hz) hu₂
  have hi : Function.Injective B.toLinearMap := fun u w he => sub_eq_zero.mp
    (hk _ (by rw [map_sub,show B u = B w from he,sub_self]))
  have hf : Module.finrank ℝ Event = Module.finrank ℝ (Event →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Event) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap]
    simp
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) hf).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hj),rfl⟩

def force (B : Event → Bil) (x u : Event) : Event →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((fderiv ℝ B x).flip u).flip u) - (fderiv ℝ B x) u u

lemma force_apply (B : Event → Bil) (x u w : Event) :
    force B x u w = (1/2 : ℝ) * fderiv ℝ B x w u u - fderiv ℝ B x u u w := rfl

def spray (B : Event → Bil) (z : State) : State :=
  (z.2,(B z.1).inverse (force B z.1 z.2))

include S in
theorem Field.smooth_spray : ContDiff ℝ ∞ (spray (metric g v A)) := by
  let B := metric g v A
  have hi : ContDiff ℝ ∞ (fun x => (B x).inverse) := contDiff_iff_contDiffAt.mpr
    (fun x => (S.invertible x).contDiffAt_map_inverse.comp x S.smooth_metric.contDiffAt)
  have hd := (S.smooth_metric.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst (F := Event))
  have hf : ContDiff ℝ ∞ (fun z : State => force B z.1 z.2) := by
    rw [contDiff_clm_apply_iff]
    intro w
    simp only [force_apply]
    exact (contDiff_const.mul
      (((hd.clm_apply contDiff_const).clm_apply contDiff_snd).clm_apply contDiff_snd)).sub
      (((hd.clm_apply contDiff_snd).clm_apply contDiff_snd).clm_apply contDiff_const)
  exact contDiff_snd.prodMk ((hi.comp contDiff_fst).clm_apply hf)

end StationaryEnds.Completeness.Spacetime
