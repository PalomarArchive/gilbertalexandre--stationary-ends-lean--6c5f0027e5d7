module

public import StationaryEnds.BareIsometry
public import StationaryEnds.KillingRigidity

/-!
# Pushforward of the stationary field by an arbitrary isometry

The metric identity and the two inverse laws are the only geometric
hypotheses on the map. The Killing equation follows by differentiating
the metric identity in time, with the full derivative of the map retained.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Killing

def push (Φ Ψ : Transform) : Transform := pd 0 Φ ∘ Ψ

def lie (g : Spacetime) (Y : Transform) (p : Event) :=
  (jacMat Y p)ᵀ * g p + (∑ k, Y p k • dMat g k p) + g p * jacMat Y p

theorem kills_iff (g : Spacetime) (Y : Transform) (p : Event) :
    KillingAt g Y p ↔ lie g Y p = 0 := by
  rw [← Matrix.ext_iff]
  simp only [KillingAt, lie, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.transpose_apply,
    Finset.sum_add_distrib, jacMat, dMat, Matrix.of_apply]
  constructor <;> intro h i j <;> specialize h i j <;>
    simp only [mul_comm] at h ⊢ <;> linarith

variable {g h : Spacetime} {Φ Ψ Y : Transform} {p : Event}

theorem jac_time (hd : ContDiffAt ℝ 2 Φ p) (hy : DifferentiableAt ℝ Y (Φ p))
    (he : Y ∘ Φ =ᶠ[𝓝 p] pd 0 Φ) :
    dMat (jacMat Φ) 0 p = jacMat Y (Φ p) * jacMat Φ p := by
  rw [← compose_jac hy (hd.differentiableAt (by norm_num))]
  ext i j
  change pd 0 (pd j (fun z => Φ z i)) p = pd j (fun z => (Y ∘ Φ) z i) p
  rw [pd_comm (contDiffAt_pi.mp hd i)]
  refine pd_congr ?_ _
  filter_upwards [he, hd.eventually (by simp)] with x hx hy
  rw [hx, pd_vec_component (hy.differentiableAt (by norm_num))]

theorem push_lie (hd : ContDiffAt ℝ 2 Φ p) (hy : DifferentiableAt ℝ Y (Φ p))
    (he : Y ∘ Φ =ᶠ[𝓝 p] pd 0 Φ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => h z i j) (Φ p)) :
    dMat (pullMetric Φ h) 0 p = (jacMat Φ p)ᵀ * lie h Y (Φ p) * jacMat Φ p := by
  have hΦd := hd.differentiableAt (by norm_num)
  have hJ (i j) : DifferentiableAt ℝ (fun z => jacMat Φ z i j) p :=
    (contDiffAt_jacMat (m := 1) hd (by norm_num) i j).differentiableAt (by norm_num)
  have hJt (i j) : DifferentiableAt ℝ (fun z => (jacMat Φ z)ᵀ i j) p := hJ j i
  have hgΦ := differentiableAt_comp_entry hg hΦd
  have h1 : ∀ i j, DifferentiableAt ℝ (fun z => ((jacMat Φ z)ᵀ * h (Φ z)) i j) p :=
    differentiableAt_mul_entry hJt hgΦ
  have hv (k : Fin 4) : jacMat Φ p k 0 = Y (Φ p) k := by
    rw [jacMat_apply_eq hΦd]
    exact (congrFun he.self_of_nhds k).symm
  rw [show pullMetric Φ h = fun z => (jacMat Φ z)ᵀ * h (Φ z) * jacMat Φ z from rfl,
    dMat_mul h1 hJ, dMat_mul hJt hgΦ, dMat_transpose, dMat_comp hg hΦd, jac_time hd hy he]
  simp only [lie, hv, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    add_assoc]

theorem push_kills (hd : ContDiffAt ℝ 2 Φ p) (hy : DifferentiableAt ℝ Y (Φ p))
    (he : Y ∘ Φ =ᶠ[𝓝 p] pd 0 Φ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => h z i j) (Φ p))
    (hm : pullMetric Φ h =ᶠ[𝓝 p] g)
    (ht : ∀ i j, pd 0 (fun z => g z i j) p = 0)
    (hi : jacMat Φ p * jacMat Ψ (Φ p) = 1) : KillingAt h Y (Φ p) := by
  have hs : dMat g 0 p = 0 := by ext i j; exact ht i j
  have ha := push_lie hd hy he hg
  rw [dMat_congr hm, hs] at ha
  have hb := congrArg (fun M => (jacMat Ψ (Φ p))ᵀ * M * jacMat Ψ (Φ p)) ha
  simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hi,
    Matrix.transpose_one, Matrix.one_mul] at hb
  rw [Matrix.mul_assoc, hi, Matrix.mul_one] at hb
  exact (kills_iff _ _ _).mpr hb.symm

variable {β δ : ℝ}

theorem time_metric_limit (pg : PowerFalloff β g) :
    Tendsto (fun p => g p 0 0) atEnd (𝓝 (-1)) := by
  simpa only [eta4, blk4_zero_zero] using!
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp pg.tendsToEta 0) 0)

theorem time_negative (pg : PowerFalloff β g) :
    ∀ᶠ p in atEnd, g p 0 0 < 0 :=
  (time_metric_limit pg).eventually (gt_mem_nhds (by norm_num))

namespace Bare

theorem push_smooth (T : Bare atEnd atEnd g h Φ Ψ) :
    ∀ᶠ q in atEnd, ContDiffAt ℝ ∞ (push Φ Ψ) q := by
  filter_upwards [T.inv, T.returns.eventually T.smooth] with q hi hp
  exact (contDiffAt_pd' hp (m := ∞) (by simp) 0).comp q hi

theorem push_eq (T : Bare atEnd atEnd g h Φ Ψ) :
    push Φ Ψ ∘ Φ =ᶠ[atEnd] pd 0 Φ :=
  T.left.mono fun _ hp => congrArg (pd 0 Φ) hp

theorem push_field (T : Bare atEnd atEnd g h Φ Ψ)
    (pg : PowerFalloff β g) (ph : PowerFalloff δ h) :
    Killing.Field h (push Φ Ψ) := by
  refine ⟨T.push_smooth, ?_⟩
  have he : ∀ᶠ p in atEnd, KillingAt h (push Φ Ψ) (Φ p) := by
    filter_upwards [T.smooth, T.sends.eventually T.push_smooth, local_tail T.push_eq,
      T.sends.eventually ph.smooth, local_tail T.metric, pg.stationary,
      T.jacobian outer_stable] with p hd hy hp hg hm ht hi
    exact push_kills (hd.of_le (by simp)) (hy.differentiableAt (by simp)) hp hg.metricNear.diff
      hm ht (mul_eq_one_comm.mp hi)
  filter_upwards [T.returns.eventually he, T.right] with p hx hp
  rwa [show Φ (Ψ p) = p from hp] at hx

theorem push_timelike (T : Bare atEnd atEnd g h Φ Ψ) (pg : PowerFalloff β g) :
    Timelike h (push Φ Ψ) := by
  have he : ∀ᶠ p in atEnd, push Φ Ψ (Φ p) ⬝ᵥ (h (Φ p) *ᵥ push Φ Ψ (Φ p)) < 0 := by
    filter_upwards [T.push_eq, T.diff, T.metric, time_negative pg] with p hp hd hm ht
    change push Φ Ψ (Φ p) = fderiv ℝ Φ p vector at hp
    rw [hp, ← pairing_pull hd hm, vector_norm]
    exact ht
  filter_upwards [T.returns.eventually he, T.right] with p hx hp
  rwa [show Φ (Ψ p) = p from hp] at hx

theorem time_unit {c : ℝ} (T : Bare atEnd atEnd g h Φ Ψ)
    (pg : PowerFalloff β g) (ph : PowerFalloff δ h) (ht : Time atEnd Φ c) :
    c = 1 ∨ c = -1 := by
  have : ADM.infinity.NeBot := (ray_tends north_norm).neBot
  have : atEnd.NeBot := tendsto_include.neBot
  have h' : (fun p => g p 0 0) =ᶠ[atEnd] fun p => c * (c * h (Φ p) 0 0) := by
    filter_upwards [T.diff, T.metric, ht] with p hd hm hc
    rw [← vector_norm g p, pairing_pull hd hm, hc, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, vector_norm]
    rfl
  have he := tendsto_nhds_unique ((time_metric_limit pg).congr' h')
    (((time_metric_limit ph).comp T.sends).const_mul c |>.const_mul c)
  exact sq_eq_one_iff.mp (by nlinarith)

theorem carries_time (T : Bare atEnd atEnd g h Φ Ψ)
    (pg : PowerFalloff β g) (ph : PowerFalloff δ h) (hn : ¬ ∀ᶠ p in atEnd, FlatAt h p) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Time atEnd Φ c := by
  obtain ⟨c, hc⟩ := (T.push_field pg ph).timelike ph hn (T.push_timelike pg)
  have ht : Time atEnd Φ c := by
    filter_upwards [T.push_eq, T.sends.eventually hc] with p hp hq
    exact hp.symm.trans hq
  exact ⟨c, T.time_unit pg ph ht, ht⟩

end Bare

end

end StationaryEnds.Punctured
