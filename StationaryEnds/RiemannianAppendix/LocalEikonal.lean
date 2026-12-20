module

public import StationaryEnds.RiemannianAppendix.DistanceVariation
public import StationaryEnds.RiemannianAppendix.QuadraticControl

/-!
# Regularity of a distance-calibrated potential

Local two-sided calibration yields a Lipschitz metric gradient.
The first variation of squared distance recovers the unique radial
velocity at every pair where the Lipschitz bound is attained.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal

variable {g : E3 → Bil3} {C : MetricConnection g} (A : Endpoint C)
  {L : Initial → E3} {x : E3} {f : E3 → ℝ} {d : E3 → E3 → ℝ}

theorem metric_lipschitz (C : MetricConnection g)
    (hl : ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K (fderiv ℝ f) U) :
    ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K (C.gradient f) U := by
  obtain ⟨U,hU,k,hk⟩ := hl
  let F := fun y => (y,fderiv ℝ f y)
  let J := fun p : E3 × (E3 →L[ℝ] ℝ) => (g p.1).inverse p.2
  have he : (g x).IsInvertible := ⟨C.musical x,rfl⟩
  have hG : ContDiffAt ℝ 1 (fun p : E3 × (E3 →L[ℝ] ℝ) => g p.1) (F x) :=
    (C.smooth.contDiffAt.comp (F x) contDiffAt_fst).of_le (by simp)
  have hi : (g (F x).1).IsInvertible := he
  have hI : ContDiffAt ℝ 1 (fun p : E3 × (E3 →L[ℝ] ℝ) => (g p.1).inverse) (F x) :=
    ContDiffAt.comp (f := fun p : E3 × (E3 →L[ℝ] ℝ) => g p.1)
      (g := ContinuousLinearMap.inverse) (F x) hi.contDiffAt_map_inverse hG
  have hJ : ContDiffAt ℝ 1 J (F x) := hI.clm_apply contDiffAt_snd
  have hF : LipschitzOnWith (max 1 k) F U := LipschitzWith.id.lipschitzOnWith.prodMk hk
  obtain ⟨l,V,hV,hv⟩ := hJ.exists_lipschitzOnWith
  have hm := (hF.continuousOn.continuousAt hU).preimage_mem_nhds hV
  have h : C.gradient f = J ∘ F := by
    funext y
    change _ = (g y).inverse _
    rw [show g y = (C.musical y).toContinuousLinearMap from rfl,
      ContinuousLinearMap.inverse_equiv]
    rfl
  rw [h]
  exact ⟨U ∩ F ⁻¹' V,inter_mem hU hm,_,hv.comp (hF.mono inter_subset_left) (fun _ hy => hy.2)⟩

theorem calibrated_log
    (hL : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ A.point (p.1,L p) = p.2)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hQ : ∀ᶠ p in 𝓝 (x,x), (f p.1 - f p.2)^2 ≤ logSquare g L p) :
    ∀ᶠ p in 𝓝 (x,x), (f p.1 - f p.2)^2 = logSquare g L p →
      L p = (f p.2 - f p.1) • C.gradient f p.1 := by
  have hf' : ∀ᶠ p in 𝓝 (x,x), DifferentiableAt ℝ f p.1 := continuousAt_fst.tendsto.eventually hf
  filter_upwards [hL,hf',hQ.eventually_nhds,A.log_first hL] with p hp hdf hne hD
  intro he
  let Q := fun y => logSquare g L (y,p.2)
  have hdp : DifferentiableAt ℝ Q p.1 := by
    have h := ((logSquare_smooth C hp.1).differentiableAt (by simp)).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
    exact h.differentiableAt
  have hm : IsLocalMin (fun y => Q y - (f y - f p.2)^2) p.1 := by
    have ht : Tendsto (fun y => (y,p.2)) (𝓝 p.1) (𝓝 p) := by
      exact (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [ht.eventually hne] with z hz
    change logSquare g L p - (f p.1 - f p.2)^2 ≤ logSquare g L (z,p.2) - (f z - f p.2)^2
    rw [he,sub_self]
    exact sub_nonneg.mpr hz
  have hd := hm.hasFDerivAt_eq_zero (hdp.hasFDerivAt.fun_sub
    ((hdf.hasFDerivAt.fun_sub (hasFDerivAt_const (f p.2) p.1)).pow 2))
  apply C.ext_vec
  intro u
  have he' := DFunLike.congr_fun hd u
  have hh : fderiv ℝ Q p.1 u = -2 * g p.1 (L p) u := hD.1 u
  simp only [sub_zero,sub_apply,smul_apply,smul_eq_mul,zero_apply,hh,Nat.reduceSub,
    pow_one,two_smul] at he'
  rw [map_smul,smul_apply,smul_eq_mul,C.gradient_pair]
  linarith

private theorem pair_nhds {P : Initial → Prop} (h : ∀ᶠ p in 𝓝 (x,x), P p) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, P (y,z) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ball x r,ball_mem_nhds _ hr,fun y hy z hz => hh ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hy hz

theorem eikonal
    (hL : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ A.point (p.1,L p) = p.2)
    (h₁ : ∀ᶠ p in 𝓝 (x,x), 0 ≤ d p.1 p.2 ∧ d p.1 p.2 ^ 2 = g p.1 (L p) (L p) ∧
      |f p.1 - f p.2| ≤ d p.1 p.2 ∧ d p.1 p.2 = d p.2 p.1)
    (h₂ : ∀ U ∈ 𝓝 x, ∃ δ > (0:ℝ), ∀ᶠ y in 𝓝 x,
      ∃ p ∈ U, ∃ q ∈ U, f p = f y + δ ∧ f q = f y - δ ∧ d y p = δ ∧ d y q = δ) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ g y (C.gradient f y) (C.gradient f y) = 1) ∧
    (∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K (C.gradient f) U) ∧
    (∀ᶠ p in 𝓝 (x,x), |f p.2 - f p.1| = d p.1 p.2 →
      p.2 = A.point (p.1,(f p.2 - f p.1) • C.gradient f p.1)) := by
  have hQ : ∀ᶠ p in 𝓝 (x,x),
      ContDiffAt ℝ ∞ (logSquare g L) p ∧ (f p.1 - f p.2)^2 ≤ logSquare g L p := by
    filter_upwards [hL,h₁] with p hp hq
    refine ⟨logSquare_smooth C hp.1,?_⟩
    rw [logSquare,←hq.2.1,←sq_abs (f p.1 - f p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hq.2.2.1 _
  have hcontact : ∀ U ∈ 𝓝 x, ∃ δ > (0:ℝ), ∀ᶠ y in 𝓝 x,
      ∃ p ∈ U, ∃ q ∈ U, f p = f y + δ ∧ f q = f y - δ ∧
        logSquare g L (y,p) = δ^2 ∧ logSquare g L (y,q) = δ^2 := by
    obtain ⟨V,hV,hh⟩ := pair_nhds h₁
    intro U hU
    obtain ⟨δ,hδ,h⟩ := h₂ (U ∩ V) (inter_mem hU hV)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [h,eventually_mem_set.mpr hV] with y hy hy'
    obtain ⟨p,hp,q,hq,hfp,hfq,hdp,hdq⟩ := hy
    exact ⟨p,hp.1,q,hq.1,hfp,hfq,(hh y hy' p hp.2).2.1.symm.trans (congrArg (·^2) hdp),
      (hh y hy' q hq.2).2.1.symm.trans (congrArg (·^2) hdq)⟩
  obtain ⟨hf,hl⟩ := QuadraticControl.two_sided hQ hcontact
  have hc := A.calibrated_log hL hf (hQ.mono fun _ h => h.2)
  refine ⟨?_,metric_lipschitz C hl,?_⟩
  · obtain ⟨U,hU,hh⟩ := pair_nhds hc
    obtain ⟨δ,hδ,h⟩ := hcontact U hU
    filter_upwards [hf,h,eventually_mem_set.mpr hU] with y hdf hy hy'
    obtain ⟨p,hp,_,_,hfp,_,hQp,_⟩ := hy
    refine ⟨hdf,?_⟩
    have he : L (y,p) = δ • C.gradient f y := by
      have ht := hh y hy' p hp (by dsimp only; rw [hQp,hfp]; ring)
      simpa only [hfp,add_sub_cancel_left] using ht
    rw [logSquare,he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hQp
    apply mul_left_cancel₀ (show δ^2 ≠ 0 by positivity)
    dsimp only at hQp
    linarith
  filter_upwards [hL,h₁,hc] with p hp hq hcal
  intro he
  have h : (f p.1 - f p.2)^2 = logSquare g L p := by
    rw [←sq_abs,abs_sub_comm,he]
    exact hq.2.1
  rw [←hcal h,hp.2]

end StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint
