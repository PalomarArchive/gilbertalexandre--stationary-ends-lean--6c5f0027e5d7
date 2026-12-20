module

public import StationaryEnds.OrientationMap
public import StationaryEnds.PowerMetric

/-!
# Oriented frames at the point of a conformal completion

The compact metric at the point is an arbitrary positive definite form.
The Hessian normalization transforms by congruence, so prescribing an
oriented orthonormal frame suffices to recover an orthonormal chart.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Unrestricted

/-- Columns of the matrix are vectors of the chosen oriented orthonormal frame. -/
structure Frame (G : Eikonal.Mat) where
  basis : Eikonal.Mat
  isometry : basisᵀ * G * basis = 1
  positive : 0 < basis.det

namespace Frame

variable {G : Eikonal.Mat}

def ofPositive (h : G.PosDef) : Frame G :=
  ⟨frameMat G, (frameMat_spec h).1, (frameMat_spec h).2⟩

def standard (h : G = 1) : Frame G := ⟨1, by simp [h], by simp⟩

variable (e : Frame G)

theorem unit : IsUnit e.basis.det := isUnit_iff_ne_zero.mpr e.positive.ne'

theorem left (x : Point) :
    orientSpace e.basis⁻¹ (orientSpace e.basis x) = x := by
  rw [orientSpace, orientSpace, mulVec_mulVec, nonsing_inv_mul _ e.unit, one_mulVec]

theorem right (x : Point) :
    orientSpace e.basis (orientSpace e.basis⁻¹ x) = x := by
  rw [orientSpace, orientSpace, mulVec_mulVec, mul_nonsing_inv _ e.unit, one_mulVec]

private theorem tends_aux {O P : Eikonal.Mat}
    (hi : ∀ x, orientSpace P (orientSpace O x) = x) :
    Tendsto (orientSpace O) puncture puncture := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(orient_tends O).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  change orientSpace O x ≠ 0
  intro he
  exact hx ((hi x).symm.trans ((congrArg (orientSpace P) he).trans (orient_zero P)))

theorem tends : Tendsto (orientSpace e.basis) puncture puncture := tends_aux e.left

theorem returns : Tendsto (orientSpace e.basis⁻¹) puncture puncture := tends_aux e.right

end Frame

section Jets

variable {f : Point → ℝ} {O : Eikonal.Mat}

theorem frame_pd (hf : DifferentiableAt ℝ f 0) (O : Eikonal.Mat) (i : Fin 3) :
    pd i (f ∘ orientSpace O) 0 = ∑ a, O a i * pd a f 0 := by
  have hd : DifferentiableAt ℝ f (orientSpace O 0) := by rw [orient_zero]; exact hf
  simpa only [orient_jac, orient_zero, smul_eq_mul] using!
    pd_comp hd (orient_smooth O 0).differentiableAt i

theorem frame_pd2 (hf : ContDiffAt ℝ 2 f 0) (O : Eikonal.Mat) (i j : Fin 3) :
    pd i (pd j (f ∘ orientSpace O)) 0 = ∑ b, O b j * ∑ a, O a i * pd a (pd b f) 0 := by
  have he : pd j (f ∘ orientSpace O) =ᶠ[𝓝 0] fun x => ∑ b, O b j * (pd b f ∘ orientSpace O) x := by
    filter_upwards [(orient_tends O).eventually (hf.eventually (by simp))] with x hx
    simpa only [orient_jac, smul_eq_mul] using!
      pd_comp (hx.differentiableAt (by norm_num)) (orient_smooth O x).differentiableAt j
  have hd (b) := (contDiffAt_pd hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    b).differentiableAt one_ne_zero
  have hd' (b) : DifferentiableAt ℝ (pd b f ∘ orientSpace O) 0 :=
    (show DifferentiableAt ℝ (pd b f) (orientSpace O 0) by rw [orient_zero]; exact hd b).comp
      0 (orient_smooth O 0).differentiableAt
  rw [pd_congr he, pd_sum _ fun b _ => (hd' b).const_mul (O b j)]
  exact Finset.sum_congr rfl fun b _ => by
    change pd i (fun x => O b j * (pd b f ∘ orientSpace O) x) 0 = _
    rw [pd_const_mul (hd' b), frame_pd (hd b)]

theorem frame_hessian {G : Eikonal.Mat} (hf : ContDiffAt ℝ 2 f 0)
    (hs : ∀ i j, pd i (pd j f) 0 = 2 * G i j)
    (e : Frame G) (i j : Fin 3) :
    pd i (pd j (f ∘ orientSpace e.basis)) 0 = 2 * (1 : Eikonal.Mat) i j := by
  rw [frame_pd2 hf, ← e.isometry]
  simp only [hs, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Jets

/-- Analytic completion identities in coordinates with no frame normalization.
The ordinary and covariant Hessians agree at the critical point. -/
structure ChartAt (Ω : Point → ℝ) (h : Point → Eikonal.Mat) : Prop where
  metric : ∀ i j, AnalyticAt ℝ (fun x => h x i j) 0
  symm : ∀ᶠ x in 𝓝 0, (h x)ᵀ = h x
  positive : (h 0).PosDef
  an : AnalyticAt ℝ Ω 0
  pos : ∀ᶠ x in puncture, 0 < Ω x
  value : Ω 0 = 0
  grad : ∀ i, pd i Ω 0 = 0
  second : ∀ i j, pd i (pd j Ω) 0 = 2 * h 0 i j

namespace ChartAt

variable {Ω : Point → ℝ} {h : Point → Eikonal.Mat}

theorem ofChart (c : Chart Ω h) : ChartAt Ω h := by
  refine ⟨c.metric, c.symm, ?_, c.an, c.pos, c.value, c.grad, ?_⟩
  · rw [c.base]
    exact PosDef.one
  · simp only [c.base, c.second, implies_true]

variable (c : ChartAt Ω h)

include c

theorem framed (e : Frame (h 0)) :
    Chart (Ω ∘ orientSpace e.basis) (pullMetric (orientSpace e.basis) h) := by
  refine ⟨?_, ?_, ?_, orient_analytic c.an _, e.tends.eventually c.pos, ?_, ?_,
    frame_hessian c.an.contDiffAt c.second e⟩
  · intro i j
    simp only [pullMetric, orient_jac, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.analyticAt_fun_sum _ fun a _ =>
      (Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul
        (orient_analytic (c.metric b a) e.basis)).mul analyticAt_const
  · filter_upwards [(orient_tends e.basis).eventually c.symm] with x hx
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hx,
      Matrix.mul_assoc]
  · rw [pullMetric, orient_zero, orient_jac, e.isometry]
  · rw [Function.comp_apply, orient_zero, c.value]
  · intro i
    simp [frame_pd c.an.differentiableAt, c.grad]

theorem smooth : MetricC3 h (inverse h) 0 :=
  metricC3_of_entries (fun i j => (c.metric i j).contDiffAt) c.symm
    (isUnit_iff_ne_zero.mpr c.positive.det_pos.ne')

theorem physical :
    ∀ᶠ x in puncture, MetricC3 (confMetric (factor Ω) h) (confInv (factor Ω) (inverse h)) x := by
  filter_upwards [c.pos, c.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    c.smooth.eventually.filter_mono nhdsWithin_le_nhds] with x hx ho hh
  exact hh.conf ((ho.contDiffAt.pow 2).inv (pow_ne_zero _ hx.ne'))
    (inv_ne_zero (pow_ne_zero _ hx.ne'))

end ChartAt

end

end StationaryEnds.Punctured
