module

public import StationaryEnds.BareIsometry
public import StationaryEnds.Theorem1Full4D

/-!
# Orthogonal maps of a punctured stationary product chart

Independent time and spatial signs preserve the full product tail.
The Jacobian is constant and its determinant includes both signs.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal SectionChange Marked Full4D Unrestricted
open scoped ContDiff

noncomputable section

def orientSpace (O : Eikonal.Mat) (x : Point) := O *ᵥ x

def orientProduct (O : Eikonal.Mat) (ε : ℝ) (p : Event) : Event :=
  Fin.cons (ε * p 0) (orientSpace O (spat p))

theorem orient_smooth (O : Eikonal.Mat) (x : Point) : AnalyticAt ℝ (orientSpace O) x :=
  analyticAt_mulVec O x

theorem orient_jac (O : Eikonal.Mat) (x : Point) : jacMat (orientSpace O) x = O := by
  have he : orientSpace O = affMap 0 O := by
    funext y
    simp [orientSpace, affMap]
  rw [he, jacMat_affMap]

theorem orient_zero (O : Eikonal.Mat) : orientSpace O 0 = 0 := Matrix.mulVec_zero O

theorem orient_spat (O : Eikonal.Mat) (ε : ℝ) (p : Event) :
    spat (orientProduct O ε p) = orientSpace O (spat p) := by
  funext i
  simp [spat, orientProduct]

theorem orient_slice (O : Eikonal.Mat) (ε : ℝ) (x : Point) :
    orientProduct O ε (slice x) = slice (orientSpace O x) := by
  rw [orientProduct, spat_slice]
  simp [slice]

theorem orientProduct_aff (O : Eikonal.Mat) (ε : ℝ) : orientProduct O ε = affMap 0 (A4 ε O) := by
  funext p i
  rw [affMap, zero_add]
  cases i using Fin.cases with
  | zero => simp [orientProduct, A4, blk4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  | succ i =>
    simp only [orientProduct, Fin.cons_succ]
    exact congrFun (spat_A4 (εt := ε) (O := O) p).symm i

theorem orientProduct_smooth (O : Eikonal.Mat) (ε : ℝ) (p : Event) :
    ContDiffAt ℝ ∞ (orientProduct O ε) p := by
  rw [orientProduct_aff]
  exact (contDiff_affMap _ _).contDiffAt

theorem orientProduct_jac (O : Eikonal.Mat) (ε : ℝ) (p : Event) :
    jacMat (orientProduct O ε) p = A4 ε O := by rw [orientProduct_aff, jacMat_affMap]

theorem orient_time (O : Eikonal.Mat) (ε : ℝ) : Time innerEnd (orientProduct O ε) ε := by
  refine Eventually.of_forall fun p => ?_
  ext i
  have hd := (orientProduct_smooth O ε p).differentiableAt (by simp)
  rw [vector, ← jacMat_apply_eq hd, orientProduct_jac, A4_col_zero]
  simp [Pi.single_apply]

variable {O : Eikonal.Mat} {ε : ℝ}

theorem orient_inverse (hO : Oᵀ * O = 1) (x : Point) :
    orientSpace Oᵀ (orientSpace O x) = x := by
  rw [orientSpace, orientSpace, mulVec_mulVec, hO, one_mulVec]

theorem orientProduct_inverse (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) (p : Event) :
    orientProduct Oᵀ ε (orientProduct O ε p) = p := by
  have he : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  ext i
  cases i using Fin.cases with
  | zero => simp [orientProduct, ← mul_assoc, he]
  | succ i =>
    have ht := orient_spat Oᵀ ε (orientProduct O ε p)
    rw [orient_spat O ε p, orient_inverse hO] at ht
    exact congrFun ht i

theorem orient_tends (O : Eikonal.Mat) : Tendsto (orientSpace O) (𝓝 0) (𝓝 0) := by
  simpa only [orient_zero] using (orient_smooth O 0).continuousAt.tendsto

theorem orient_puncture (hO : Oᵀ * O = 1) :
    Tendsto (orientSpace O) puncture puncture := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(orient_tends O).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  change orientSpace O x ≠ 0
  intro he
  exact hx ((orient_inverse hO x).symm.trans
    ((congrArg (orientSpace Oᵀ) he).trans (orient_zero Oᵀ)))

theorem orientProduct_tends (hO : Oᵀ * O = 1) (ε : ℝ) :
    Tendsto (orientProduct O ε) innerEnd innerEnd := by
  apply tendsto_comap_iff.mpr
  simpa only [Function.comp_def, orient_spat] using
    (orient_puncture hO).comp (show Tendsto spat innerEnd puncture from tendsto_comap)

theorem orientProduct_bare {g h : Spacetime} (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1)
    (he : pullMetric (orientProduct O ε) h =ᶠ[innerEnd] g) :
    Bare innerEnd innerEnd g h (orientProduct O ε) (orientProduct Oᵀ ε) := by
  refine ⟨orientProduct_tends hO _, orientProduct_tends (orth_transpose hO) _,
    Eventually.of_forall (orientProduct_inverse hO hε), ?_,
    Eventually.of_forall (orientProduct_smooth _ _),
    Eventually.of_forall (orientProduct_smooth _ _), he⟩
  exact Eventually.of_forall fun p => by
    simpa only [Function.comp_apply, Matrix.transpose_transpose, id_eq] using
      orientProduct_inverse (orth_transpose hO) hε p

theorem orient_analytic {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (O : Eikonal.Mat) :
    AnalyticAt ℝ (f ∘ orientSpace O) 0 :=
  hf.comp_of_eq (orient_smooth O 0) (orient_zero O)

private theorem orient_pd {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (O : Eikonal.Mat)
    (i : Fin 3) :
    pd i (f ∘ orientSpace O) 0 = ∑ a, O a i * pd a f 0 := by
  have hd : DifferentiableAt ℝ f (orientSpace O 0) := by rw [orient_zero]; exact hf.differentiableAt
  simpa only [orient_jac, orient_zero, smul_eq_mul] using!
    pd_comp hd (orient_smooth O 0).differentiableAt i

private theorem orient_pd2 {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (O : Eikonal.Mat)
    (i j : Fin 3) :
    pd i (pd j (f ∘ orientSpace O)) 0 = ∑ b, O b j * ∑ a, O a i * pd a (pd b f) 0 := by
  have he : pd j (f ∘ orientSpace O) =ᶠ[𝓝 0] fun x => ∑ b, O b j * (pd b f ∘ orientSpace O) x := by
    filter_upwards [(orient_tends O).eventually hf.eventually_analyticAt] with x hx
    simpa only [orient_jac, smul_eq_mul] using!
      pd_comp hx.differentiableAt (orient_smooth O x).differentiableAt j
  have hd (b) : DifferentiableAt ℝ (pd b f ∘ orientSpace O) 0 :=
    (orient_analytic (analyticAt_pd hf b) O).differentiableAt
  rw [pd_congr he, pd_sum _ fun b _ => (hd b).const_mul (O b j)]
  exact Finset.sum_congr rfl fun b _ => by
    change pd i (fun x => O b j * (pd b f ∘ orientSpace O) x) 0 = _
    rw [pd_const_mul (hd b), orient_pd (analyticAt_pd hf b)]

/-- Both the orthonormal frame normalization and the Hessian normalization
survive an orthogonal change of the spatial coordinates. -/
theorem orient_chart {Ω : Point → ℝ} {g : Point → Eikonal.Mat} (h : Chart Ω g)
    (hO : Oᵀ * O = 1) : Chart (Ω ∘ orientSpace O) (pullMetric (orientSpace O) g) := by
  refine ⟨?_, ?_, ?_, orient_analytic h.an O, (orient_puncture hO).eventually h.pos,
    ?_, ?_, ?_⟩
  · intro i j
    simp only [pullMetric, orient_jac, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.analyticAt_fun_sum _ fun a _ =>
      (Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul
        (orient_analytic (h.metric b a) O)).mul analyticAt_const
  · filter_upwards [(orient_tends O).eventually h.symm] with x hx
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hx,
      Matrix.mul_assoc]
  · rw [pullMetric, orient_zero, h.base, Matrix.mul_one, orient_jac, hO]
  · rw [Function.comp_apply, orient_zero, h.value]
  · intro i
    simp [orient_pd h.an, h.grad]
  · intro i j
    rw [orient_pd2 h.an]
    have he := congrArg (fun M : Eikonal.Mat => M i j) hO
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at he
    conv_lhs =>
      simp only [h.second, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end

end StationaryEnds.Punctured
