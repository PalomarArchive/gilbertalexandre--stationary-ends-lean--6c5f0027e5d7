module

public import StationaryEnds.Completion.ComparisonC2
public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# Local geodesic profiles for a twice continuously differentiable metric
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff

set_option maxSynthPendingDepth 7

abbrev Point := Coord
abbrev Pair := Point × Point
abbrev Form := Point →L[ℝ] Point →L[ℝ] ℝ
abbrev Time := Icc (0 : ℝ) 1
abbrev VProfile := C(Time,Point)
abbrev Initial := Point × VProfile

abbrev J : VProfile →L[ℝ] VProfile := primitive zero_le_one

abbrev flat : Point →L[ℝ] VProfile := constantPath Time Point

abbrev start : Time := ⟨0,left_mem_Icc.mpr zero_le_one⟩
abbrev finish : Time := ⟨1,right_mem_Icc.mpr zero_le_one⟩

abbrev atTime (t : Time) : VProfile →L[ℝ] Point := ContinuousMap.evalCLM ℝ t

def phasePath : Initial →L[ℝ] C(Time,Pair) := by
  let L : Initial →ₗ[ℝ] C(Time,Pair) := {
    toFun := fun u => (flat u.1 + J u.2).prodMk u.2
    map_add' := by
      intro a b
      have h : flat (a.1+b.1) + J (a.2+b.2) =
          (flat a.1 + J a.2) + (flat b.1 + J b.2) := by
        rw [map_add,map_add,add_add_add_comm]
      exact congrArg (fun z : VProfile => z.prodMk (a.2+b.2)) h
    map_smul' := by
      intro r a
      have h : flat (r • a.1) + J (r • a.2) = r • (flat a.1 + J a.2) := by
        rw [map_smul,map_smul,smul_add]
      exact congrArg (fun z : VProfile => z.prodMk (r • a.2)) h }
  refine L.mkContinuous (‖flat‖ + ‖J‖ + 1) fun u => ?_
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖((flat u.1 + J u.2) t,u.2 t)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le ((ContinuousMap.norm_coe_le_norm _ _).trans ?_)
    ((u.2.norm_coe_le_norm _).trans ?_)
  · have ha := flat.le_opNorm u.1
    have hb := J.le_opNorm u.2
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le u) (norm_nonneg flat),
      mul_le_mul_of_nonneg_left (norm_snd_le u) (norm_nonneg J),norm_nonneg u]
  · nlinarith [norm_snd_le u,mul_nonneg (norm_nonneg flat) (norm_nonneg u),
      mul_nonneg (norm_nonneg J) (norm_nonneg u)]

theorem phasePath_apply (u : Initial) (t : Time) :
    phasePath u t = (u.1 + J u.2 t,u.2 t) := rfl

def correct : VProfile →L[ℝ] VProfile :=
  J - flat.comp ((atTime finish).comp (J.comp J))

def force (f : C(Pair,Point)) (u : Initial) : VProfile := f.comp (phasePath u)

def equation (f : C(Pair,Point)) (u : Initial) : Initial :=
  (u.1,u.2 - correct (force f u))

def datum : Pair →L[ℝ] Initial :=
  (ContinuousLinearMap.fst ℝ Point Point).prod
    (flat.comp (ContinuousLinearMap.snd ℝ Point Point - ContinuousLinearMap.fst ℝ Point Point))

variable {f : C(Pair,Point)} {x : Point}

theorem c1_post (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (f.comp : C(Time,Pair) → VProfile) := by
  let D : C(Pair, Pair →L[ℝ] Point) := ⟨_,hf.continuous_fderiv (by simp)⟩
  let H := f.comp (⟨Prod.snd, continuous_snd⟩ : C(Time × Pair,Pair))
  let H' := D.comp (⟨Prod.snd, continuous_snd⟩ : C(Time × Pair,Pair))
  have hs : ContDiff ℝ (↑(0:ℕ)) (D.comp : C(Time,Pair) → C(Time, Pair →L[ℝ] Point)) := by
    rw [Nat.cast_zero,contDiff_zero]
    exact ContinuousMap.continuous_postcomp _
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have h := contDiffAt_superpose_succ (H := H) (D := H')
    (u := u) (Eventually.of_forall fun v t => (hf.differentiable (by simp) (v t)).hasFDerivAt)
    hs.contDiffAt
  rw [Nat.cast_zero,zero_add] at h
  exact h

theorem force_deriv (hf : ContDiff ℝ 1 f) (hd : HasFDerivAt (𝕜 := ℝ) f 0 (x,0)) :
    HasFDerivAt (𝕜 := ℝ) (force f) 0 (x,0) := by
  have h : ContDiff ℝ 1 (force f) := (c1_post hf).comp phasePath.contDiff
  have H := (h.differentiable (by simp) (x,0)).hasFDerivAt
  suffices fderiv ℝ (force f) (x,0) = 0 from this ▸ H
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousMap.ext
  intro t
  have ha := (atTime t).hasFDerivAt.comp _ H
  have hb : phasePath (x,0) t = (x,0) := by simp [phasePath_apply]
  have hd' := hd
  rw [← hb] at hd'
  have he := hd'.comp (x,0) (((ContinuousMap.evalCLM ℝ t).comp phasePath).hasFDerivAt)
  exact DFunLike.congr_fun (ha.unique he) v

theorem solve_profiles (hf : ContDiff ℝ 1 f)
    (hz : f (x,0) = 0) (hd : HasFDerivAt (𝕜 := ℝ) f 0 (x,0)) :
    ∃ V : Pair → VProfile, V (x,x) = 0 ∧ ContDiffAt ℝ 1 V (x,x) ∧
      HasFDerivAt V ((ContinuousLinearMap.snd ℝ Point VProfile).comp datum) (x,x) ∧
      (∀ᶠ y in 𝓝 x, f (y,0) = 0 → V (y,y) = 0) ∧
      ∀ᶠ p in 𝓝 (x,x), V p = flat (p.2 - p.1) + correct (force f (p.1,V p)) := by
  let p : Initial := (x,0)
  have h₀ : force f p = 0 := by
    ext t : 1
    change f (phasePath (x,0) t) = 0
    simpa only [phasePath_apply,map_zero,ContinuousMap.zero_apply,add_zero] using hz
  have h₁ : equation f p = p := by simp [equation,h₀]
  have hs : ContDiff ℝ 1 (equation f) :=
    contDiff_fst.prodMk (contDiff_snd.sub
      (correct.contDiff.comp ((c1_post hf).comp phasePath.contDiff)))
  let L := ContinuousLinearEquiv.refl ℝ Initial
  have hC : HasFDerivAt (𝕜 := ℝ) (fun u => correct (force f u)) 0 p := by
    simpa only [ContinuousLinearMap.comp_zero] using!
      correct.hasFDerivAt.comp p (force_deriv hf hd)
  have hE : HasFDerivAt (equation f) (L : Initial →L[ℝ] Initial) p := by
    have ht := (ContinuousLinearMap.snd ℝ Point VProfile).hasFDerivAt.sub hC
    rw [sub_zero] at ht
    exact (ContinuousLinearMap.fst ℝ Point VProfile).hasFDerivAt.prodMk ht
  have h₂ := hs.contDiffAt.hasStrictFDerivAt hE (by simp)
  let e := h₂.toOpenPartialHomeomorph (equation f)
  have hu : p ∈ e.source := h₂.mem_toOpenPartialHomeomorph_source
  have hv : p ∈ e.target := h₁ ▸ e.map_source hu
  have he : e.symm p = p := by
    have h : e.symm (equation f p) = p := e.left_inv hu
    rwa [h₁] at h
  have hsi : ContDiffAt ℝ 1 e.symm p := e.contDiffAt_symm hv (he.symm ▸ hE) hs.contDiffAt
  have he' : equation f ∘ e.symm =ᶠ[𝓝 p] id :=
    by filter_upwards [e.open_target.mem_nhds hv] with y hy using e.right_inv hy
  have hi : HasFDerivAt e.symm (L : Initial →L[ℝ] Initial) p := by
    have hi' := (hsi.differentiableAt (by simp)).hasFDerivAt
    have hZ : HasFDerivAt (equation f) (L : Initial →L[ℝ] Initial) (e.symm p) := by rwa [he]
    have H : fderiv ℝ e.symm p = (L : Initial →L[ℝ] Initial) :=
      (hZ.comp p hi').unique ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq he')
    rwa [← H]
  have h₃ : datum (x,x) = p := by
    change (x,flat (x-x)) = (x,0)
    rw [sub_self,map_zero]
  have h₄ : Tendsto datum (𝓝 (x,x)) (𝓝 p) := by
    simpa only [h₃] using (datum.continuous.tendsto (x,x))
  refine ⟨fun z => (e.symm (datum z)).2,by dsimp only; rw [h₃,he],?_,?_,?_,?_⟩
  · exact (ContDiffAt.comp (f := datum) (g := e.symm) (x,x)
      (by rwa [h₃]) datum.contDiff.contDiffAt).snd
  · have h₅ : HasFDerivAt e.symm (L : Initial →L[ℝ] Initial) (datum (x,x)) := by rwa [h₃]
    exact (ContinuousLinearMap.snd ℝ Point VProfile).hasFDerivAt.comp (x,x)
      (h₅.comp _ datum.hasFDerivAt)
  · have ht : Tendsto (fun y : Point => (y,(0:VProfile))) (𝓝 x) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [ht.eventually (e.open_source.mem_nhds hu)] with y hy
    intro hz'
    have h₀' : force f (y,0) = 0 := by
      ext t : 1
      change f (phasePath (y,0) t) = 0
      simpa only [phasePath_apply,map_zero,ContinuousMap.zero_apply,add_zero] using hz'
    have he₀ : datum (y,y) = e (y,0) := by
      change (y,flat (y-y)) = equation f (y,0)
      simp [equation,h₀']
    rw [he₀,e.left_inv hy]
  · filter_upwards [h₄.eventually he'] with z h
    have hx : (e.symm (datum z)).1 = z.1 := congrArg Prod.fst h
    have hy : (e.symm (datum z)).2 - correct (force f (e.symm (datum z))) =
        flat (z.2-z.1) := congrArg Prod.snd h
    rw [← hx] at *
    exact sub_eq_iff_eq_add.mp hy

end StationaryEnds.Comparison.LocalDistance
