module

public import StationaryEnds.RiemannianAppendix.FrameSpray

/-!
# Orthonormal frames in radial gauge

Each geodesic carries the initial orthonormal frame by parallel
translation. Rescaling the initial velocity rescales time in this
linear equation. This identifies the radial derivative of the frame
field, including at the centre and without a choice of inverse chart.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g}
  {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {p : X}

/-- A scaled exponential map equipped with a radially parallel frame.
The frame is orthonormal in the original ambient metric. -/
structure NormalFrame (C : MetricConnection g) (S : ℝ) where
  positive : 0 < S
  F : E3 → E3
  W : E3 → Frame
  smoothF : ContDiff ℝ ∞ F
  smoothW : ContDiff ℝ ∞ W
  ortho : ∀ x, OrthonormalAt (g (F x)) (W x)
  radial : ∀ x, fderiv ℝ F x x = S • W x x
  parallel : ∀ x v, fderiv ℝ W x x v = -(C.Γ (F x) (fderiv ℝ F x x) (W x v))

namespace Exponential

variable (A : C.Exponential Φ p)

structure Transport (W : E3 → ℝ → Frame) : Prop where
  initial : ∀ u, W u 0 = fderiv ℝ A.F 0
  column : ∀ u v, C.Parallel (A.ray u) (A.vel u) 1 (fun s => W u s v)
  smooth : ContDiff ℝ ∞ (fun x => W x 1)

theorem transport [ProperSpace X] [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) :
    ∃ W, A.Transport W := by
  obtain ⟨Y,hy,hd,hs⟩ := C.smooth_frames h zero_le_one
  let B := fderiv ℝ A.F 0
  let Z (u : E3) : FrameSpace := ((A.F 0,B u),B)
  refine ⟨fun u s => (Y (Z u) s).2,?_,?_,?_⟩
  · intro u
    rw [hy]
  · intro u v t ht
    have hb := C.geodesic_of_spray (C.frameSpray_base (hd (Z u)))
    have he := hb.unique (A.geodesic u 0 1) (by simp [hy,Z,ray]) (by simp [hy,Z,B,vel])
    have hc := C.frameSpray_column (hd (Z u)) v t ht
    rw [he.1 ht,he.2 ht] at hc
    exact hc
  · have hz : ContDiff ℝ ∞ Z :=
      (contDiff_const.prodMk B.contDiff).prodMk contDiff_const
    exact ((hs 1 (right_mem_Icc.mpr zero_le_one)).comp hz).snd

variable {A} {W : E3 → ℝ → Frame}

theorem Transport.ortho (H : A.Transport W) (x : E3) :
    OrthonormalAt (g (A.F x)) (W x 1) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g (A.F x) (W x 1 v) (W x 1 w) = ⟪v,w⟫
  have he := (H.column x v).pairing (H.column x w) (A.geodesic x 0 1)
    (right_mem_Icc.mpr zero_le_one)
  simpa [ray, H.initial, frame_pairing A.ortho] using he

theorem Transport.radial (H : A.Transport W) (x : E3) :
    fderiv ℝ A.F x x = W x 1 x := by
  have hg := A.geodesic x 0 1
  have hv : C.Parallel (A.ray x) (A.vel x) 1 (A.vel x) := hg.motion
  have hh := hv.uniq (H.column x x) hg (by simp [vel,H.initial])
    (right_mem_Icc.mpr zero_le_one)
  simpa [vel] using hh

theorem Transport.rescale (H : A.Transport W) (x v : E3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    W (t • x) 1 v = W x t v := by
  have hv : C.Parallel (A.ray (t • x)) (A.vel (t • x)) 1
      (fun s => W x (s * t) v) := by
    intro s hs
    have hst : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
    have hder : HasDerivAt (fun w : ℝ => w * t) t s := by
      simpa using (hasDerivAt_id' s).mul_const t
    refine ((H.column x v _ hst).scomp s hder).congr_deriv ?_
    simp only [ray, vel, smul_smul,map_smul,smul_apply,smul_neg]
  have he := (H.column (t • x) v).uniq hv (A.geodesic (t • x) 0 1)
    (by simp [H.initial]) (right_mem_Icc.mpr zero_le_one)
  simpa using he

theorem Transport.parallel (H : A.Transport W) (x v : E3) :
    fderiv ℝ (fun u => W u 1) x x v = -(C.Γ (A.F x) (fderiv ℝ A.F x x) (W x 1 v)) := by
  have hi : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hd : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hw := (H.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd
  have he := (ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp_hasDerivAt _ hw
  have hh : HasDerivWithinAt (fun s : ℝ => W (s • x) 1 v)
      (-(C.Γ (A.ray x 1) (A.vel x 1) (W x 1 v))) (Icc 0 1) 1 :=
    (H.column x v 1 hi).hasDerivWithinAt.congr
      (fun _ ht => H.rescale x v ht) (H.rescale x v hi)
  have hu := uniqueDiffOn_Icc zero_lt_one 1 hi
  simpa [ray,vel] using (he.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)

private theorem scaled_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E3 → E} (hf : ContDiff ℝ ∞ F) (S : ℝ) (x : E3) :
    fderiv ℝ (fun y => F (S • y)) x x = fderiv ℝ F (S • x) (S • x) := by
  let L := S • ContinuousLinearMap.id ℝ E3
  exact congrArg (fun f : E3 →L[ℝ] E => f x)
    (((hf.differentiable (by simp) _).hasFDerivAt.comp x L.hasFDerivAt).fderiv)

theorem normalFrame (A : C.Exponential Φ p) [ProperSpace X] [MeasurableSpace X] {μ : Measure X}
    (h : Physical μ Φ g) {S : ℝ} (hS : 0 < S) :
    ∃ N : C.NormalFrame S, N.F = (fun x => A.F (S • x)) := by
  obtain ⟨W,H⟩ := A.transport h
  have hs : ContDiff ℝ ∞ (fun x : E3 => S • x) := (S • ContinuousLinearMap.id ℝ E3).contDiff
  refine ⟨⟨hS, fun x => A.F (S • x), fun x => W (S • x) 1, A.smooth.comp hs,
    H.smooth.comp hs, fun x => H.ortho _, ?_, ?_⟩,rfl⟩
  · intro x
    rw [scaled_deriv A.smooth,H.radial,map_smul]
  · intro x v
    rw [scaled_deriv A.smooth, scaled_deriv H.smooth,H.parallel]

end Exponential

end StationaryEnds.RiemannianAppendix.MetricConnection
