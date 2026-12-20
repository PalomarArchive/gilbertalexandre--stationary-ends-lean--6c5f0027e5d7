module

public import StationaryEnds.Completion.KerrPullback
public import StationaryEnds.FunctionSurface

/-!
# The stationary Kerr germ and its intrinsic moments

Ricci flatness and the shift equation extend across the rotation axis
by continuity. In the standard frame the intrinsic, recursively projected
moments characterize the resulting stationary vacuum germ.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured SectionChange Marked

namespace Cartesian

variable {μ a : ℝ} {x : Point}

theorem dense {f g : Profile} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, y 0 ≠ 0 → f y = g y) : f x = g x := by
  by_cases h0 : x 0 = 0
  · let Y (t : ℝ) := x + t • (Pi.single (0 : Fin 3) (1 : ℝ))
    have ht : Tendsto Y (𝓝[≠] 0) (𝓝 x) := by
      have hc : Continuous Y := by unfold Y; fun_prop
      simpa [Y] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    have hfg : f ∘ Y =ᶠ[𝓝[≠] 0] g ∘ Y := by
      filter_upwards [ht.eventually he,self_mem_nhdsWithin] with t ht h
      exact ht (by simpa [Y,h0] using (show t ≠ 0 from h))
    exact tendsto_nhds_unique ((hf.tendsto.comp ht).congr' hfg) (hg.tendsto.comp ht)
  · exact he.self_of_nhds h0

theorem curvature_continuous {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} (h : MetricC3 g gi p) (i j : Fin n) : ContinuousAt (ricci g gi i j) p := by
  have hc (a b c) := (h.contDiffAt_christoffel a b c).continuousAt
  have hd (i a b c) :=
    (contDiffAt_pd (h.contDiffAt_christoffel a b c) (m:=1) (by norm_num) i).continuousAt
  unfold ricci riemann
  fun_prop

theorem twist_continuous (H : Region μ a x) (hg : MetricC3 (orbit μ a) (inverse (orbit μ a)) x)
    (i j : Fin 3) : ContinuousAt (fun z => (fields μ a).twist z i j) x := by
  have hm (k l) := (hg.smooth k l).continuousAt
  have hi (k l) := (hg.smoothInv k l).continuousAt
  have hv := H.smooth_v.continuousAt
  have hw (k) := (contDiffAt_pd H.smooth_w (m:=1) (by simp) k).continuousAt
  have hn := (pow_pos H.lapse 2).ne'
  simp only [Fields.twist,fields,twistComp,Matrix.det_fin_three]
  fun_prop (disch:=assumption)

theorem curl_continuous (H : Region μ a x) (i j : Fin 3) :
    ContinuousAt (fun z => curl (shift μ a) z i j) x := by
  have hd (i j) := (contDiffAt_pd (contDiffAt_pi.mp H.smooth_shift j)
    (m:=1) (by simp) i).continuousAt
  exact (hd i j).sub (hd j i)

theorem primitive (μ a : ℝ) : ∀ᶠ x in puncture, (fields μ a).Primitive 1 (shift μ a) x := by
  filter_upwards [puncture_stable ((eventually_region μ a).and (orbit_regular μ a))] with x hx
  obtain ⟨h,hg⟩ := hx.self_of_nhds
  refine ⟨h.smooth_shift,fun i j => ?_⟩
  rw [one_mul]
  apply dense (curl_continuous h i j) (twist_continuous h hg i j)
  filter_upwards [hx] with y hy hy'
  exact (Sector.primitive ⟨hy.1,hy'⟩ hy.2).2 i j |>.trans (one_mul _)

theorem vacuum (μ a : ℝ) : ∀ᶠ x in puncture, ∀ i j,
    ricci ((fields μ a).metric (shift μ a)) (fun y => ((fields μ a).metric (shift μ a) y)⁻¹)
      i j (slice x) = 0 := by
  have hc : Continuous slice := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · simpa [slice] using (continuous_apply (A:=fun _ : Fin 3 => ℝ) j)
  filter_upwards [puncture_stable ((eventually_region μ a).and (spacetime_regular μ a))] with x hx
  intro i j
  have h := curvature_continuous hx.self_of_nhds.2 i j
  apply dense (h.comp hc.continuousAt) continuousAt_const
  filter_upwards [hx] with y hy hy'
  have H : Sector μ a (spat (slice y)) := by rw [spat_slice]; exact ⟨hy.1,hy'⟩
  exact H.vacuum hy.2 i j

end Cartesian

/-- The physical Kerr spacetime, explicitly continued through the
azimuthal coordinate singularity. -/
def physical (μ a : ℝ) : PhysicalEnd where
  V := Cartesian.v μ a
  W := Cartesian.w μ a
  γ := Cartesian.orbit μ a
  α := Cartesian.shift μ a
  Ω := defining μ a
  h := canonical μ a
  M := mass μ a
  J := current μ a
  chart := ChartAt.ofChart (canonical_chart μ a)
  mass := (mass_trace μ a).left
  current := (current_trace μ a).left
  positive := (Cartesian.eventually_region μ a).mono fun _ h => h.lapse
  metric_extension := (Cartesian.eventually_region μ a).mono fun _ h => h.extension
  mass_extension := (Cartesian.eventually_region μ a).mono fun _ h => h.mass
  current_extension := (Cartesian.eventually_region μ a).mono fun _ h => h.current
  shift := (Cartesian.primitive μ a).mono fun _ h => h.1
  twist := (Cartesian.primitive μ a).mono fun _ h i j => (h.2 i j).trans (one_mul _)
  vacuum := Cartesian.vacuum μ a

def framed (μ a : ℝ) : FramedEnd := ⟨physical μ a,Frame.standard (canonical_chart μ a).base⟩

open Full4D

theorem moments (μ a : ℝ) : (framed μ a).moments = (kerrMF μ a,kerrJF μ a) := by
  have c := ChartAt.ofChart (canonical_chart μ a)
  obtain ⟨_,hG,hM⟩ := c.frame_data (mass_trace μ a).left
  obtain ⟨_,hH,hJ⟩ := c.frame_data (current_trace μ a).left
  simp only [FramedEnd.moments, framed,PhysicalEnd.moments,physical,
    Frame.standard,Matrix.transpose_one,rot_one]
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · simp only [kerrMF,kerrMJ_re]
    exact (atZero_ghTensorSTF_eq hG (canonical_chart μ a).base hM n).trans
      (canonical_moments μ a n).1
  · simp only [kerrJF,kerrMJ_im]
    exact (atZero_ghTensorSTF_eq hH (canonical_chart μ a).base hJ n).trans
      (canonical_moments μ a n).2

theorem isometric_iff (A : FramedEnd) (μ a : ℝ) :
    A.Isometric (framed μ a) ↔ A.moments = (kerrMF μ a,kerrJF μ a) := by
  rw [FramedEnd.isometric_iff,moments]

end

end StationaryEnds.Kerr
