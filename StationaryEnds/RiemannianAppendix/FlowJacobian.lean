module

public import StationaryEnds.RiemannianAppendix.SmoothFlow
public import StationaryEnds.RiemannianAppendix.AdaptedFrame
public import StationaryEnds.TwistAndMonopole

/-!
# The Jacobian of a metric flow

Differentiate the variational equation by commuting the initial
position and time derivatives. At time zero the Gram matrix in an
orthonormal frame is the identity. Its first variation therefore
computes the infinitesimal volume change in that frame.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Evolutions.FullFlow

variable {g : E3 → Bil3} {V : E3 → E3} (Y : FullFlow V)

def slice (t : ℝ) (x : E3) := Y.map (x,t)

def spaceD (x : E3) (t : ℝ) := fderiv ℝ (Y.slice t) x

theorem slice_smooth (t : ℝ) : ContDiff ℝ ∞ (Y.slice t) :=
  Y.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem spaceD_zero (x : E3) : Y.spaceD x 0 = ContinuousLinearMap.id ℝ E3 := by
  rw [spaceD,show Y.slice 0 = id from funext Y.zero,fderiv_id]

theorem spaceD_apply (x u : E3) (t : ℝ) :
    Y.spaceD x t u = fderiv ℝ Y.map (x,t) (u,0) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hasFDerivAt_const t x)
  have he := ((Y.smooth.differentiable (by simp) (x,t)).hasFDerivAt.comp x hd).fderiv
  exact DFunLike.congr_fun he u


theorem time_zero (x : E3) : fderiv ℝ Y.map (x,0) (0,1) = V x := by
  have hd := (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' (0:ℝ))
  have he := (Y.smooth.differentiable (by simp) (x,0)).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (he.unique (Y.solve x 0)).trans (congrArg V (Y.zero x))

variable (hV : ContDiff ℝ ∞ V)

include hV

theorem mixed (x u : E3) :
    fderiv ℝ (fderiv ℝ Y.map) (x,0) (u,0) (0,1) = fderiv ℝ V x u := by
  have hd : HasDerivAt (fun t : ℝ => (x + t • u,(0:ℝ))) (u,0) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x).prodMk
      (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have hs : ContDiff ℝ ∞ (fderiv ℝ Y.map) := Y.smooth.fderiv_right (by simp)
  have hh := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hm := hh.clm_apply (hasDerivAt_const (0:ℝ) ((0:E3),(1:ℝ)))
  simp only [Function.comp_apply,zero_smul,add_zero,map_zero,Y.time_zero] at hm
  exact hm.unique (along (hV.differentiable (by simp)) x u)


theorem variation_zero (x u : E3) :
    HasDerivAt (fun t => Y.spaceD x t u) (fderiv ℝ V x u) 0 := by
  have hd := (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' (0:ℝ))
  have hs : ContDiff ℝ ∞ (fderiv ℝ Y.map) := Y.smooth.fderiv_right (by simp)
  have hh := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hm := hh.clm_apply (hasDerivAt_const (0:ℝ) (u,(0:ℝ)))
  simp only [Function.comp_apply,add_zero,map_zero] at hm
  rw [Y.smooth.contDiffAt.isSymmSndFDerivAt (by simp) (0,1) (u,0),Y.mixed hV] at hm
  simpa only [Y.spaceD_apply] using hm

theorem spaceD_compose (x : E3) (s t : ℝ) :
    Y.spaceD x (s+t) = (Y.spaceD (Y.map (x,s)) t).comp (Y.spaceD x s) := by
  have he : Y.slice (s+t) = Y.slice t ∘ Y.slice s :=
    funext fun x => (Y.compose hV x s t).symm
  rw [spaceD,he]
  exact fderiv_comp x ((Y.slice_smooth _).differentiable (by simp) _)
    ((Y.slice_smooth _).differentiable (by simp) _)

omit hV in
theorem gram_deriv {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {N : Matrix (Fin 3) (Fin 3) ℝ} (h : M 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (N i j) 0) :
    HasDerivAt (fun t => (M t).det) N.trace 0 := by
  let A := fun t i j => M t i j
  let B := fun i j => N i j
  have ha : HasDerivAt A B 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hd i j
  have hb : HasDerivAt (fun t : ℝ => A 0 + t • B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add (A 0)
  have hc := (differentiable_detArr (A 0)).hasFDerivAt
  have hd' := hc.comp_hasDerivAt 0 ha
  have he : HasFDerivAt detArr (fderiv ℝ detArr (A 0))
      ((fun t : ℝ => A 0 + t • B) 0) := by simpa
  refine hd'.congr_deriv ((he.comp_hasDerivAt 0 hb).unique ?_)
  have hline : detArr ∘ (fun t : ℝ => A 0 + t • B) = fun t => (1 + t • N).det := by
    unfold A B
    rw [h]
    rfl
  rw [hline]
  exact hasDerivAt_det_one_add_smul N

variable (C : MetricConnection g)

def volumeJac (g : E3 → Bil3) (x : E3) (t : ℝ) :=
  |(Y.spaceD x t).det| * density (g (Y.map (x,t))) / density (g x)

omit hV in
include C in
theorem density_pos (x : E3) : 0 < density (g x) := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  have h := hW.density_eq
  exact pos_of_mul_pos_right (show 0 < |W.det| * density (g x) by rw [h]; exact one_pos)
    (abs_nonneg _)

omit hV in
include C in
theorem volumeJac_zero (x : E3) : Y.volumeJac g x 0 = 1 := by
  simp [volumeJac,Y.spaceD_zero,Y.zero,(density_pos C x).ne']
  change |LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)| = 1
  simp

include C

theorem volumeJac_mul (x : E3) (s t : ℝ) :
    Y.volumeJac g x (s+t) = Y.volumeJac g x s * Y.volumeJac g (Y.map (x,s)) t := by
  have hp := density_pos C x
  have hq := density_pos C (Y.map (x,s))
  rw [volumeJac,Y.spaceD_compose hV,abs_det_comp,← Y.compose hV,volumeJac,volumeJac]
  field_simp

theorem volumeJac_pos (x : E3) (t : ℝ) : 0 < Y.volumeJac g x t := by
  have h := Y.volumeJac_mul hV C x t (-t)
  rw [add_neg_cancel,Y.volumeJac_zero C] at h
  have hne := left_ne_zero_of_mul (show Y.volumeJac g x t *
    Y.volumeJac g (Y.map (x,t)) (-t) ≠ 0 by rw [← h]; exact one_ne_zero)
  exact lt_of_le_of_ne (by unfold volumeJac density; positivity) hne.symm

omit hV C in
theorem volumeJac_frame (x : E3) {W : Frame} (hw : OrthonormalAt (g x) W) (t : ℝ) :
    Y.volumeJac g x t =
      density ((g (Y.map (x,t))).bilinearComp ((Y.spaceD x t).comp W) ((Y.spaceD x t).comp W)) := by
  have h := density_pull (g (Y.map (x,t))) zero_lt_one ((Y.spaceD x t).comp W)
  simp only [one_pow,inv_one,one_smul,one_mul,abs_det_comp] at h
  have hn := right_ne_zero_of_mul
    (show |W.det| * density (g x) ≠ 0 by rw [hw.density_eq]; exact one_ne_zero)
  rw [h,volumeJac,div_eq_iff hn]
  linear_combination - |(Y.spaceD x t).det| * density (g (Y.map (x,t))) * hw.density_eq

theorem stretch (x u v : E3) :
    HasDerivAt (fun t => g (Y.map (x,t)) (Y.spaceD x t u) (Y.spaceD x t v))
      (g x (C.covD V x u) v + g x u (C.covD V x v)) 0 := by
  have h := C.product_rule (Y.solve x 0) (Y.variation_zero hV x u) (Y.variation_zero hV x v)
  simpa only [Y.zero,Y.spaceD_zero,ContinuousLinearMap.id_apply,covD,add_apply] using h

theorem volumeJac_deriv_zero (x : E3) {W : Frame} (hw : OrthonormalAt (g x) W) :
    HasDerivAt (Y.volumeJac g x)
      (∑ i, g x (C.covD V x (W (axes i))) (W (axes i))) 0 := by
  let M := fun t => gram ((g (Y.map (x,t))).bilinearComp
    ((Y.spaceD x t).comp W) ((Y.spaceD x t).comp W))
  let N := Matrix.of fun i j => g x (C.covD V x (W (axes i))) (W (axes j)) +
    g x (W (axes i)) (C.covD V x (W (axes j)))
  have hm : M 0 = 1 := by
    unfold OrthonormalAt at hw
    simp [M,Y.zero,Y.spaceD_zero,hw,gram_flat]
  have hd : ∀ i j, HasDerivAt (fun t => M t i j) (N i j) 0 :=
    fun i j => Y.stretch hV C x (W (axes i)) (W (axes j))
  have hh := (gram_deriv hm hd).sqrt (by rw [hm,Matrix.det_one]; exact one_ne_zero)
  rw [show Y.volumeJac g x = fun t => √(M t).det from funext (Y.volumeJac_frame x hw)]
  refine hh.congr_deriv ?_
  rw [hm,Matrix.det_one,Real.sqrt_one,mul_one,Matrix.trace,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [N,Matrix.diag_apply,Matrix.of_apply]
  rw [C.symm x (W (axes i))]
  ring

theorem volumeJac_deriv (x : E3) (t : ℝ) {W : Frame}
    (hw : OrthonormalAt (g (Y.map (x,t))) W) :
    HasDerivAt (Y.volumeJac g x)
      ((∑ i, g (Y.map (x,t)) (C.covD V (Y.map (x,t)) (W (axes i))) (W (axes i))) *
        Y.volumeJac g x t) t := by
  have hd := Y.volumeJac_deriv_zero hV C (Y.map (x,t)) hw
  rw [← sub_self t] at hd
  have hh := HasDerivAt.comp_sub_const t t (hd.mul_const (Y.volumeJac g x t))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    dsimp only
    rw [mul_comm,← Y.volumeJac_mul hV C,show t + (s-t) = s by ring])

omit hV C in
theorem spaceD_continuous : Continuous (fun p : E3 × ℝ => Y.spaceD p.1 p.2) := by
  have he : (fun p : E3 × ℝ => Y.spaceD p.1 p.2) =
      fun p => (fderiv ℝ Y.map p).comp (ContinuousLinearMap.inl ℝ E3 ℝ) :=
    funext fun p => ContinuousLinearMap.ext fun u => Y.spaceD_apply p.1 u p.2
  rw [he]
  exact (Y.smooth.fderiv_right (m := ∞) (by simp)).continuous.clm_comp continuous_const

omit hV in
theorem volumeJac_continuous : Continuous (fun p : E3 × ℝ => Y.volumeJac g p.1 p.2) := by
  have h := density_continuous.comp C.smooth.continuous
  exact (((ContinuousLinearMap.continuous_det.comp Y.spaceD_continuous).abs).mul
    (h.comp Y.smooth.continuous)).div (h.comp continuous_fst) (fun p => (density_pos C p.1).ne')

end Evolutions.FullFlow

end StationaryEnds.RiemannianAppendix
