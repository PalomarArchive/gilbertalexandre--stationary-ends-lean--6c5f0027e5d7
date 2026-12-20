module

public import StationaryEnds.PhysicalEnd
public import StationaryEnds.CompactClassification

/-!
# Geroch–Hansen tensors in arbitrary analytic completion charts

The recursive definition uses the metric trace-free projection at
every stage in the original coordinates. Only after evaluating at the
added point do we contract with the specified orthonormal frame.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Full4D CoordinateHansen Unrestricted

/-- Positivity of the Cholesky radicands follows from the three leading
principal minors of the positive definite compact metric. -/
theorem chol_positive {G : Eikonal.Mat} (hg : G.PosDef) : CholPos G := by
  have hs : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hg.isHermitian
  have h₁ : 0 < G 0 0 := hg.diag_pos
  have h₂ := (hg.submatrix (e := Fin.castSucc) (Fin.castSucc_injective 2)).det_pos
  rw [Matrix.det_fin_two] at h₂
  change 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0 at h₂
  rw [symm_apply_of_transpose hs 0 1] at h₂
  have h₃ := hg.det_pos
  rw [Matrix.det_fin_three, symm_apply_of_transpose hs 0 1, symm_apply_of_transpose hs 0 2,
    symm_apply_of_transpose hs 1 2] at h₃
  have h₀ : c00 G ^ 2 = G 0 0 := Real.sq_sqrt h₁.le
  have h₁₁ : 0 < G 1 1 - c10 G ^ 2 := by
    rw [c10, div_pow, h₀]
    field_simp
    nlinarith
  refine ⟨h₁, h₁₁, ?_⟩
  have h₄ : c11 G ^ 2 = G 1 1 - c10 G ^ 2 := Real.sq_sqrt h₁₁.le
  rw [c21, div_pow, h₄]
  apply sub_pos.mpr
  rw [div_lt_iff₀ h₁₁]
  simp only [c20, c10, div_pow, h₀, div_mul_div_comm, ← sq]
  field_simp
  nlinarith

namespace ChartAt

variable {Ω φ : Point → ℝ} {h : Point → Eikonal.Mat} (c : ChartAt Ω h)

include c

theorem localData (hp : AnalyticAt ℝ φ 0) : Hansen.LocalData h (inverse h) φ 0 :=
  ⟨c.smooth, c.metric, Theorem1.analyticAt_inv_entry c.metric
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr c.positive.det_pos.ne')), hp⟩

theorem positive_near : ∀ᶠ x in 𝓝 0, (h x).PosDef := by
  let f := Frame.ofPositive c.positive
  filter_upwards [(orient_tends f.basis⁻¹).eventually (c.framed f).eventually_posDef] with x hx
  have hin : Function.Injective f.basis⁻¹.mulVec := Function.LeftInverse.injective f.right
  have hp := hx.conjTranspose_mul_mul_same hin
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, pullMetric, orient_jac, f.right,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, mul_nonsing_inv _ f.unit,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ f.unit, Matrix.mul_one]
    at hp
  exact hp

theorem frame_data (hp : AnalyticAt ℝ φ 0) :
    ∃ ε, FrameData ε h (inverse h) ∧ ContDiffOn ℝ ∞ φ (Metric.ball 0 ε) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (c.positive_near.and (c.localData hp).near)
  have hg (a b) : AnalyticOnNhd ℝ (fun x => h x a b) (Metric.ball 0 ε) :=
    fun x hx => (hball x hx).2.metric a b
  have hi (a b) : AnalyticOnNhd ℝ (fun x => inverse h x a b) (Metric.ball 0 ε) :=
    fun x hx => (hball x hx).2.inv a b
  have hr (a b) := analyticOnNhd_ricci hg hi a b
  have hs (a b) : AnalyticOnNhd ℝ (tfRicci h (inverse h) a b) (Metric.ball 0 ε) := by
    intro x hx
    have hd : AnalyticAt ℝ (scalarCurv h (inverse h)) x :=
      Hansen.sum_an fun i => Hansen.sum_an fun j => (hi i j x hx).mul (hr i j x hx)
    exact (hr a b x hx).sub ((analyticAt_const.mul hd).mul (hg a b x hx))
  refine ⟨ε, ⟨hε, fun a b => (hg a b).contDiffOn_of_completeSpace,
    fun a b => (hi a b).contDiffOn_of_completeSpace,
    fun a b => (hs a b).contDiffOn_of_completeSpace,
    fun x hx => (hball x hx).2.valid.inv.self_of_nhds,
    fun x hx => (hball x hx).2.valid.symm.self_of_nhds,
    fun x hx => chol_positive (hball x hx).1⟩, ?_⟩
  exact fun x hx => (hball x hx).2.potential.contDiffAt.contDiffWithinAt

end ChartAt

namespace Frame

variable {G : Eikonal.Mat} {n : ℕ} (e : Frame G)

theorem chol_orthogonal (hg : G.PosDef) : (e.basisᵀ * cholL G)ᵀ * (e.basisᵀ * cholL G) = 1 := by
  apply mul_eq_one_comm.mp
  have hs : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hg.isHermitian
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc e.basisᵀ, cholL_mul_transpose (chol_positive hg) hs, e.isometry]

theorem euclidean (hg : G.PosDef) (v : Point) : gqM G (e.basis *ᵥ v) = ∑ a, v a ^ 2 := by
  have hs : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hg.isHermitian
  have he := sum_sq_transpose_mulVec (e.basisᵀ * cholL G) v
  have hu := mul_eq_one_comm.mp (e.chol_orthogonal hg)
  rw [hu, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
    sum_sq_transpose_mulVec, cholL_mul_transpose (chol_positive hg) hs] at he
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at he
  simpa only [gqM, sq] using he

theorem stf (hg : G.PosDef) (T : Tensor n) :
    rot e.basisᵀ (stfGT G T) = stfProj n (rot e.basisᵀ T) := by
  rw [stfGT, rot_mul, rot_stfProj _ (e.chol_orthogonal hg), rot_mul, Matrix.mul_assoc,
    cholL_mul_cholInv (chol_positive hg), Matrix.mul_one]

end Frame

section Projection

variable {ε : ℝ} {g : Point → Eikonal.Mat} {Ω φ : Point → ℝ} {n : ℕ}

theorem frame_trace (e : Frame (g 0)) (hg : (g 0).PosDef) (hε : 0 < ε) {Q : TField n}
    (hn : Negl ε g n Q) : stfProj n (rot e.basisᵀ (atZero Q)) = 0 := by
  have h0 := Metric.mem_ball_self (x := (0 : Point)) hε
  rcases n with _ | _ | k
  · have : atZero Q = 0 := by ext i; exact hn 0 h0 i
    rw [this, show rot e.basisᵀ (0 : Tensor 0) = 0 by ext; simp, map_zero]
  · have : atZero Q = 0 := by ext i; exact hn 0 h0 i
    rw [this, show rot e.basisᵀ (0 : Tensor 1) = 0 by ext; simp, map_zero]
  · obtain ⟨R, -, hR⟩ := hn
    refine Eq.trans (Hansen.stf_of_symT ?_) (stfProj_tprod_delta2 (rot e.basisᵀ (atZero R)))
    intro v
    rw [symT_tprod, symT_delta2, symT_rot, symT_rot, Matrix.transpose_transpose, ← atPt_zero,
      ← atPt_zero, ← symF_eq_symT, ← symF_eq_symT, hR 0 h0, e.euclidean hg, mul_comm]

theorem frame_project (e : Frame (g 0)) (hg : (g 0).PosDef) (n : ℕ) :
    rot e.basisᵀ (atZero (ghTensorSTF g (inverse g) φ n)) ∈ StationaryEnds.stf n := by
  rcases n with _ | n
  · exact mem_stf_of_le_one (by norm_num) _
  · have hW : ∃ W : TField (n + 1), ghTensorSTF g (inverse g) φ (n + 1) = stfGF g W := by
      rcases n with _ | n <;> exact ⟨_, rfl⟩
    obtain ⟨W, hW⟩ := hW
    rw [hW]
    change rot _ (stfGT _ (atPt _ _)) ∈ _
    rw [e.stf hg]
    exact stfProj_mem _

theorem deferred_frame (c : ChartAt Ω g) (e : Frame (g 0))
    (hp : AnalyticAt ℝ φ 0) (n : ℕ) :
    stfProj n (rot e.basisᵀ (atZero (ghTensor g (inverse g) φ n))) =
      rot e.basisᵀ (atZero (ghTensorSTF g (inverse g) φ n)) := by
  obtain ⟨ε, hD, hφ⟩ := c.frame_data hp
  have hz := frame_trace e c.positive hD.pos (main_pair hD hφ n).1.2.2
  have he : atZero (fun i x => ghTensor g (inverse g) φ n i x -
      ghTensorSTF g (inverse g) φ n i x) =
      atZero (ghTensor g (inverse g) φ n) - atZero (ghTensorSTF g (inverse g) φ n) := rfl
  rwa [he, rot_sub, map_sub, sub_eq_zero, stfProj_of_mem (frame_project e c.positive n)] at hz

theorem frame_moment (c : ChartAt Ω g) (e : Frame (g 0)) (hp : AnalyticAt ℝ φ 0) (n : ℕ) :
    rot e.basisᵀ (atZero (ghTensorSTF g (inverse g) φ n)) =
      ghMoment (pullMetric (orientSpace e.basis) g)
        (inverse (pullMetric (orientSpace e.basis) g)) (φ ∘ orientSpace e.basis) n := by
  rw [← deferred_frame c e hp, ghMoment]
  have h : Hansen.Pullback (pullMetric (orientSpace e.basis) g)
      (inverse (pullMetric (orientSpace e.basis) g)) g (inverse g)
      (φ ∘ orientSpace e.basis) φ (orientSpace e.basis) 0 := by
    refine ⟨(ChartAt.ofChart (c.framed e)).localData (orient_analytic hp _),
      ?_, orient_smooth _ _, EventuallyEq.rfl, EventuallyEq.rfl⟩
    rw [orient_zero]
    exact c.localData hp
  refine Hansen.stf_of_symT fun v => ?_
  rw [symT_rot, Matrix.transpose_transpose]
  have hs := h.symbol (z := ((0, 0), v)) n
  have hl : Hansen.lift (orientSpace e.basis) ((0, 0), v) =
      ((0, 0), e.basis *ᵥ v) := by simp [Hansen.lift, orient_zero, orient_jac]
  rw [hl] at hs
  exact hs.symm

end Projection

/-- The original-coordinate iterated metric STF tensor agrees with the
deferred projection in every compact chart whose basis is orthonormal
at the added point. Radial gauge is unnecessary. -/
theorem Compact.iterative (A : Compact) :
    A.moments = ((fun n => atZero (ghTensorSTF A.g (inverse A.g) A.M n)),
      (fun n => atZero (ghTensorSTF A.g (inverse A.g) A.J n))) := by
  have c := ChartAt.ofChart A.chart
  obtain ⟨ε, hD, hφ⟩ := c.frame_data A.mass
  obtain ⟨δ, hE, hψ⟩ := c.frame_data A.current
  exact Prod.ext (funext fun n => (atZero_ghTensorSTF_eq hD A.chart.base hφ n).symm)
    (funext fun n => (atZero_ghTensorSTF_eq hE A.chart.base hψ n).symm)

namespace PhysicalEnd

variable (A : PhysicalEnd) (e : Frame (A.h 0))

/-- Evaluate the original-coordinate Hansen tensors in the chosen frame. -/
def moments : Moments × Moments :=
  ((fun n => rot e.basisᵀ (atZero (ghTensorSTF A.h (inverse A.h) A.M n))),
    (fun n => rot e.basisᵀ (atZero (ghTensorSTF A.h (inverse A.h) A.J n))))

theorem moments_framed : A.moments e = (A.framed e).moments :=
  Prod.ext (funext (frame_moment A.chart e A.mass)) (funext (frame_moment A.chart e A.current))

theorem admissible : Admissible (A.moments e) := by
  rw [A.moments_framed]
  exact (A.framed e).admissible

theorem moments_ofCompact (B : Compact) :
    (ofCompact B).moments (Frame.standard B.chart.base) = B.moments := by
  rw [B.iterative]
  simp only [moments, ofCompact, Frame.standard, Matrix.transpose_one, rot_one]

theorem realize {m : Moments × Moments} (hm : Admissible m) :
    ∃ (B : PhysicalEnd) (f : Frame (B.h 0)), B.moments f = m := by
  obtain ⟨B, hB⟩ := Compact.realize hm
  exact ⟨ofCompact B, Frame.standard B.chart.base, (moments_ofCompact B).trans hB⟩

end PhysicalEnd

end

end StationaryEnds.Punctured
