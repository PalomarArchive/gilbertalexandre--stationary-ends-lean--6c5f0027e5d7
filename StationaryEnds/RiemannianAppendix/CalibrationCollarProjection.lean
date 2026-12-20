module

public import StationaryEnds.RiemannianAppendix.CalibrationCollar

/-!
# The projection and midpoint hypotheses at a regular cut

The physical gradient flow and its footpoint projection realize the
normal contraction on the unscaled compact domain. Its tangential
stretch is measured using the intrinsic face distance.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection Blowdown GradientFlow Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X} {R a D w L τ : ℝ}
    {g : E3 → Bil3} {C : MetricConnection g} {T : RegularCut o R a D w}
    {P : Side T.core} (B : MetricFace C Φ μ P) (Q : Controls g Φ D L)
    (hb : T.Bounds C Φ L)
    {x y : X}

variable (U : LengthDomain Φ (closure P.U) 1) (p : U.Point)

def side_height (p : U.Point) := normalHeight T (U.e p)

omit [ProperSpace X] [PreconnectedSpace X] in
include B in
theorem height_zero (hx : U.e p ∈ frontier P.U) : side_height U p = 0 := by
  rw [side_height,normalHeight,levelGap,T.boundary
    (hR := by exact B.scale) (P.frontier_subset (T.closed B.scale) hx),sub_self,mul_zero]

include B Q hb

theorem side_projection (hx : U.e p ∈ frontier P.U) :
    Nonempty (Projection B.Point p (face_base U B) (windowSize D w L*R)
      (stretchFactor D w L / R) (side_height U)) := by
  classical
  let r := windowSize D w L*R
  have hr := mul_pos (window_pos Q.D_pos B.regular Q.L_pos) B.scale
  have hd (q : U.Point) (hq : q ∈ closedBall p r) :
      dist (U.e p) (U.e q) ≤ 3*(windowSize D w L*R) := by
    refine (compactDomain U).inclusion p q |>.trans ?_
    rw [dist_comm]
    exact (mem_closedBall.mp hq).trans (by unfold r; linarith)
  let a (q : U.Point) := if hq : q ∈ closedBall p r then
    facepoint B _ (tube_data B Q hb hx (hd q hq)).2 else facepoint B _ hx
  have he (q : U.Point) (hq : q ∈ closedBall p r) :
      Φ (a q).x = B.F.foot (U.e q) := by
    simp only [a,hq,↓reduceDIte,facepoint,Φ.apply_symm_apply]
  let V := fun t (q : U.Point) => (compactDomain U).π (vertical B t (U.e q))
  have hV (q : U.Point) (hq : q ∈ closedBall p r) :
      MapsTo (fun t => vertical B t (U.e q)) (Icc (0:ℝ) 1) (range (compactDomain U).i) := by
    rw [compact_range]
    exact fun t ht => (vertical_info B Q hb hx (hd q hq) q.mem _ ht).1
  refine ⟨⟨a,?_,V,?_,?_,?_,?_,?_⟩⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro q hq z hz
    have hs := zero_le_one.trans (stretchFactor_ge B.regular Q.L_pos D)
    rw [Real.coe_toNNReal _ (div_nonneg hs B.scale.le),B.physical_distance,he _ hq,he _ hz]
    obtain ⟨s⟩ := Segment.exists_of_length C B.physical Q.length (U.e q) (U.e z)
    have hl := tube_data B Q hb hx (hd q hq)
    have hm : dist (U.e q) (U.e z) ≤ reach w L * R := by
      have hm := (compactDomain U).inclusion q z
      have hk : dist q z ≤ 2 * r := by
        linarith [dist_triangle_right q z p,show dist q p ≤ r from mem_closedBall.mp hq,
          show dist z p ≤ r from mem_closedBall.mp hz]
      have hs : 2*windowSize D w L ≤ reach w L := by
        linarith [show windowSize D w L ≤ reach w L/4 from min_le_left _ _,
          reach_pos B.regular Q.L_pos]
      refine hm.trans (hk.trans ?_)
      unfold r
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs B.scale.le
    refine (B.F.face_lipschitz B.scale Q.D_pos B.regular Q.L_pos hb
      B.physical s hl.1 hl.2 hm).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((compactDomain U).inclusion q z) hs) B.scale.le
  · have hc : Continuous (fun t : ℝ × U.Point => vertical B t.1 (U.e t.2)) :=
      (vertical_cont B).comp (continuous_fst.prodMk (U.continuous.comp continuous_snd))
    exact (compactDomain U).inside.comp hc.continuousOn (fun t ht => hV _ ht.2 ht.1)
  · intro q hq
    rw [face_base,he q hq]
    unfold V
    rw [vertical_start]
  · intro q _
    unfold V
    rw [vertical_tip]
    exact (compactDomain U).left q
  · intro q hq
    exact mul_nonneg (mul_nonneg (cost_pos Q.D_pos B.regular).le B.scale.le)
      ((level_side B Q hb hx (hd q hq)).mp q.mem)
  intro q hq
  have hc : Continuous (fun t => vertical B t (U.e q)) :=
    (vertical_cont B).comp (continuous_id.prodMk continuous_const)
  exact ((compactDomain U).paths _ hc.continuousOn (hV q hq)).trans
    (vertical_bound B Q hb hx (hd q hq) q.mem)

omit [PreconnectedSpace X] in
theorem side_gap (hx : U.e p ∈ frontier P.U) :
    Height (compactDomain U) C Φ (levelGap T) p (windowSize D w L*R) (9*(L/R^2)) := by
  have hR := B.scale
  have hL := Q.L_pos
  have hs (z : E3) (hd : dist (U.e p) (Φ z) ≤ 3*(windowSize D w L*R)) :
      z ∈ T.strip Φ := narrow_strip B.regular
    ((tube_data B Q hb hx hd).1.trans (by linarith [width_pos B.regular]))
  refine ⟨by positivity,fun y hy => ?_,fun z hz => ?_,fun z hz v hv => ?_⟩
  · rw [compact_range]
    exact level_side B Q hb hx hy
  · exact (B.F.regular _ (hs z hz)).sub contDiffAt_const
  have ht := hs z hz
  have hg : C.gradient (levelGap T ∘ Φ) = C.gradient (T.pull Φ) := by
    funext z
    change (C.musical z).symm (fderiv ℝ (fun z => T.pull Φ z - T.t) z) = _
    rw [fderiv_sub_const]
    rfl
  have hcomp (i j : Fin 3) : |C.components (T.pull Φ) z i j| ≤ L/R^2 := by
    have he := hb.hessian z ht i j
    rw [RegularCut.metricHessian,Φ.symm_apply_apply,abs_mul,
      abs_of_pos (by positivity : 0 < R^2)] at he
    rwa [le_div_iff₀ (by positivity),mul_comm]
  rw [MetricConnection.hessian,hg]
  have hh := C.adapted_bound (f := T.pull Φ) (C.gradient (T.pull Φ)) hcomp v
  rw [hv,mul_one] at hh
  exact (le_abs_self _).trans hh

omit [PreconnectedSpace X] in
theorem side_height_bound (hx : U.e p ∈ frontier P.U) :
    ∃ K, MidHeight (side_height U) p (windowSize D w L*R) K ∧
      K * (windowSize D w L*R) ≤ 1/2 := by
  have hA := cost_pos Q.D_pos B.regular
  have hL := Q.L_pos
  have hR := B.scale
  let c := cost D w * R
  refine ⟨c * (8*(9*(L/R^2))),?_,?_⟩
  · intro x y z hx' hy hz d hd h₁ h₂ h₃
    have hh := Height.midpoint B.physical Q.length (side_gap B Q hb U p hx)
      x y z hx' hy hz d hd h₁ h₂ h₃
    change levelGap T (U.e x) + levelGap T (U.e z) ≤
      2*levelGap T (U.e y) + 8*(9*(L/R^2))*d^2 at hh
    unfold side_height normalHeight c
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hA hR).le]
  have hk : windowSize D w L ≤ 1/(144*cost D w*L) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hk
  unfold c
  rw [show cost D w * R * (8*(9*(L/R^2))) * (windowSize D w L*R) =
    windowSize D w L * (144*cost D w*L) / 2 by field_simp; ring]
  linarith

omit Q hb in
def onFace (F : C(U.Point,Circle)) : C(B.Point,Circle) :=
  F.comp ⟨face_base U B,(face_base_lip U B).continuous⟩

omit Q hb [ProperSpace X] in
theorem nonzero (F : C(U.Point,Circle)) {γ : RectLoop B.Point}
    (h : winding (onFace B U F) γ ≠ 0) : 0 < optimum F := by
  let δ := γ.post (face_base_lip U B).lipschitzOnWith (subset_univ _)
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous (onFace B U F).continuous
  have hd : Lift δ.path F u 0 1 := ⟨hu.cont,hu.coe⟩
  have he : winding F δ = winding (onFace B U F) γ := by
    apply Int.cast_injective (α := ℝ)
    rw [winding_eq _ _ hd,winding_eq _ _ hu]
  exact optimum_pos _ (he ▸ h)

theorem control [CompactSpace B.Point]
    (hr : ∀ z, Φ z ∈ closure P.U → ∀ v, 0 ≤ C.ricci z v)
    (hf : frontier (closure P.U) = frontier P.U)
    (F : C(U.Point,Circle)) (hM : 0 < optimum F)
    (hdiam : Metric.diam (univ : Set B.Point) ≤ windowSize D w L/4) :
    ∃ v : C(U.Point,ℝ), Tight (adjusted F v) (optimum F) ∧
      optimum F*R ≤ 2*(stretchFactor D w L + 1) * optimum (onFace B U (adjusted F v)) := by
  obtain ⟨z,hz⟩ := U.connected.nonempty
  let o := U.point _ hz
  obtain ⟨v,ht⟩ := optimal (compactDomain U).shortest F o
  refine ⟨v,ht,?_⟩
  have hR := B.scale
  have hT := mul_pos (window_pos Q.D_pos B.regular Q.L_pos) hR
  obtain ⟨x,y,z,hx,h₁,h₂⟩ := Domain.calibrated C B.physical Q.length
    (compactDomain U) (by rw [compact_range]; exact hr) F v o ht hM hT
  rw [compact_range,hf] at hx
  obtain ⟨A⟩ := side_projection B Q hb U x hx
  obtain ⟨K,hK,hK'⟩ := side_height_bound B Q hb U x hx
  have hD : 0 ≤ stretchFactor D w L / R :=
    div_nonneg (zero_le_one.trans (stretchFactor_ge B.regular Q.L_pos D)) hR.le
  have he := A.compare (face_intrinsic B).minimize (compactDomain U).shortest ht hM hT
    hD hR (face_base_lip U B) (height_zero B U x hx)
    (by linarith [mul_le_mul_of_nonneg_left hdiam hR.le]) hK hK' h₁ h₂
  rw [div_mul_cancel₀ _ hR.ne'] at he
  exact he

end StationaryEnds.RiemannianAppendix.Cut.Calibration
