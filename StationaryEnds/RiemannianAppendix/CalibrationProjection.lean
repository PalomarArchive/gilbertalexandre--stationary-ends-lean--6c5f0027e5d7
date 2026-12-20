module

public import StationaryEnds.RiemannianAppendix.CalibrationMidpoint

/-!
# The collar projection estimate for a lifted increment

Projecting a path to the boundary preserves its increment up to
the two vertical lifts. Their costs are controlled by the actual
heights of the endpoints. A single-valued correction on the small
boundary costs at most its diameter times the two Lipschitz constants.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P Q : Type*} [MetricSpace P] [MetricSpace Q]

/-- Continuous real increments for a continuous family of paths, even
when its starting map has no global real determination. -/
theorem lift_family {X : Type*} [TopologicalSpace X] {S : Set X} {p : ℝ → X → P}
    (hp : ContinuousOn (Function.uncurry p) (Icc 0 1 ×ˢ S)) (F : C(P,Circle)) :
    ∃ w : X → ℝ, ContinuousOn w S ∧
      ∀ x ∈ S, ∃ u, Lift (fun t => p t x) F u 0 1 ∧ u 1-u 0 = w x := by
  classical
  let G := fun q : unitInterval × S => p q.1 q.2
  have hc : Continuous G := hp.comp_continuous
    (f := fun q : unitInterval × S => (q.1.val,q.2.val))
    (by fun_prop) (fun q => ⟨q.1.property,q.2.property⟩)
  let H : C(unitInterval × S,Circle) :=
    ⟨fun q => F (G q) - F (G (0,q.2)),by fun_prop⟩
  let f₀ : C(S,ℝ) := 0
  have he (x : S) : H (0,x) = (f₀ x : Circle) := by simp [H,f₀]
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let V := cov.liftHomotopy H f₀ he
  let w := fun x => if hx : x ∈ S then V (1,⟨x,hx⟩) else (0:ℝ)
  have hw (x : X) (hx : x ∈ S) : w x = V (1,⟨x,hx⟩) := by simp only [w,hx,↓reduceDIte]
  refine ⟨w,?_,fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (V.continuous.comp (continuous_const.prodMk continuous_id)).congr
      (fun x => (hw _ x.property).symm)
  let x' : S := ⟨x,hx⟩
  let v := fun t : unitInterval => V (t,x')
  have hc' : Continuous v := V.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (F (p 0 x))
  let u := fun t => IccExtend zero_le_one v t + a
  refine ⟨u,⟨((continuous_IccExtend_iff.mpr hc').add continuous_const).continuousOn,fun t ht => ?_⟩,?_⟩
  · unfold u
    rw [IccExtend_of_mem _ _ ht,AddCircle.coe_add,ha]
    have hv : (v ⟨t,ht⟩ : Circle) = F (p t x) - F (p 0 x) :=
      congrFun (cov.liftHomotopy_lifts H f₀ he) (⟨t,ht⟩,x')
    rw [hv,sub_add_cancel]
  unfold u
  rw [IccExtend_of_mem _ _ (right_mem_Icc.mpr zero_le_one),
    IccExtend_of_mem _ _ (left_mem_Icc.mpr zero_le_one),hw x hx]
  change V (1,x') + a - (V (0,x') + a) = V (1,x')
  have h₀ : V (0,x') = 0 := cov.liftHomotopy_zero H f₀ he x'
  rw [h₀,zero_add,add_sub_cancel_right]

variable {F : C(P,Circle)} {M K R T D : ℝ} {x y : P} {b : Q → P}

theorem tight_base (h : Tight F M) (hb : LipschitzWith R.toNNReal b) (hR : 0 ≤ R) :
    Tight (F.comp ⟨b,hb.continuous⟩) (M*R) := by
  rintro x y d r ⟨hd,p,u,hp,rfl,rfl,hl,hu,rfl⟩
  have he : eVariationOn (b ∘ p) (Icc 0 1) ≤ ENNReal.ofReal (R*d) := by
    rw [ENNReal.ofReal_mul hR]
    exact (hb.lipschitzOnWith.comp_eVariationOn_le (show MapsTo p (Icc 0 1) univ from mapsTo_univ _ _)).trans (mul_le_mul_right hl _)
  rw [mul_assoc]
  exact h (show Way F (b (p 0)) (b (p 1)) (R*d) (u 1-u 0) from
    ⟨mul_nonneg hR hd,_,_,hb.continuous.comp_continuousOn hp,rfl,rfl,he,⟨hu.cont,hu.coe⟩,rfl⟩)

theorem adjustment_bound {G : C(Q,Circle)} {N : ℝ} (hG : Tight G M)
    (H : HasMinimizers Q) {w : C(Q,ℝ)} (hw : Tight (adjusted G w) N) (x y : Q) :
    |w y - w x| ≤ (M+N) * dist x y := by
  obtain ⟨r,hd⟩ := H.way G x y
  have h₁ := abs_le.mp (hG hd)
  obtain ⟨ha,p,u,hp,hx,hy,hl,hu,rfl⟩ := hd
  have h₂ := abs_le.mp (hw
    (show Way (adjusted G w) x y (dist x y) ((u 1 + w (p 1)) - (u 0 + w (p 0))) from
    ⟨ha,p,_,hp,hx,hy,hl,adjusted_lift hu hp w,rfl⟩))
  rw [hx,hy] at h₂
  rw [abs_le]
  constructor <;> linarith


structure Projection (Q : Type*) [MetricSpace Q] (x : P) (b : Q → P)
    (T D : ℝ) (H : P → ℝ) where
  foot : P → Q
  lip : LipschitzOnWith D.toNNReal foot (closedBall x T)
  path : ℝ → P → P
  cont : ContinuousOn (Function.uncurry path) (Icc 0 1 ×ˢ closedBall x T)
  base : ∀ y ∈ closedBall x T, path 0 y = b (foot y)
  tip : ∀ y ∈ closedBall x T, path 1 y = y
  height : ∀ y ∈ closedBall x T, 0 ≤ H y
  travel : ∀ y ∈ closedBall x T,
    eVariationOn (fun t => path t y) (Icc 0 1) ≤ ENNReal.ofReal (H y)

namespace Projection

variable {H : P → ℝ} (A : Projection Q x b T D H)

theorem change (ht : Tight F M) :
    ∃ z : P → ℝ, ContinuousOn z (closedBall x T) ∧ ∀ y ∈ closedBall x T,
      |z y| ≤ M * H y ∧ (z y : Circle) = F y - F (b (A.foot y)) := by
  obtain ⟨z,hz,he⟩ := lift_family A.cont F
  refine ⟨z,hz,fun y hy => ?_⟩
  obtain ⟨u,hu,he'⟩ := he y hy
  have hc : ContinuousOn (fun t => A.path t y) (Icc 0 1) :=
    A.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht' => ⟨ht',hy⟩)
  have hw : Way F (b (A.foot y)) y (H y) (z y) :=
    ⟨A.height _ hy,_,_,hc,A.base _ hy,A.tip _ hy,A.travel _ hy,hu,he'⟩
  exact ⟨ht hw,hw.endpoints⟩

include A

theorem estimate [CompactSpace Q] (hg : HasMinimizers Q) (ht : Tight F M) (hM : 0 < M)
    (hT : 0 < T) (hD : 0 ≤ D) (hR : 0 < R) (hb : LipschitzWith R.toNNReal b)
    (hx : H x = 0) {r : ℝ} (hW : Way F x y T r) :
    let N := optimum (F.comp ⟨b,hb.continuous⟩)
    |r| ≤ N * (D*T) + (M*R + N) * Metric.diam (univ : Set Q) + M * H y := by
  let G := F.comp ⟨b,hb.continuous⟩
  obtain ⟨w,hw⟩ := optimal hg G (A.foot x)
  obtain ⟨z,hz,hz'⟩ := A.change ht
  obtain ⟨p,u,B,h₀,h₁,hr⟩ := arc_of_way F.continuous hW
  have hm : MapsTo p (Icc 0 1) (closedBall x T) := by
    intro s hs
    rw [mem_closedBall,← h₀]
    have he := B.speed s hs 0 (by simp)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1] at he
    exact he.trans (mul_le_of_le_one_right hT.le hs.2)
  have hc := A.lip.continuousOn.comp B.cont hm
  let v := fun t => u t - z (p t) + w (A.foot (p t))
  have hv : Lift (A.foot ∘ p) (adjusted G w) v 0 1 := by
    refine ⟨(B.lift.cont.sub (hz.comp B.cont hm)).add
      (w.continuous.comp_continuousOn hc),fun t ht' => ?_⟩
    unfold v
    rw [AddCircle.coe_add,AddCircle.coe_sub,(hz' _ (hm ht')).2,B.lift.coe _ ht',
      sub_sub_cancel]
    rfl
  have hl : eVariationOn (A.foot ∘ p) (Icc 0 1) ≤ ENNReal.ofReal (D*T) := by
    rw [ENNReal.ofReal_mul hD]
    have hle : eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal T := by
      simpa using variation_bound (u := fun s => T*s) (p := p) (fun s hs t ht hst => by
        simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_sub] using B.speed t ht s hs)
    exact (A.lip.comp_eVariationOn_le hm).trans (mul_le_mul_right hle _)
  have hu := abs_le.mp (hw
    (show Way (adjusted G w) (A.foot (p 0)) (A.foot (p 1)) (D*T) (v 1-v 0)
      from ⟨mul_nonneg hD hT.le,_,_,hc,rfl,rfl,hl,hv,rfl⟩))
  unfold v at hu
  rw [h₀,h₁] at hu
  have h₃ := adjustment_bound (tight_base ht hb hR.le) hg hw (A.foot x) (A.foot y)
  have hn := optimum_nonneg G (A.foot x)
  have h₄ := abs_le.mp (h₃.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
    isBounded_of_compactSpace (mem_univ _) (mem_univ _)) (by positivity)))
  have hm₀ := hm (left_mem_Icc.mpr zero_le_one)
  have hm₁ := hm (right_mem_Icc.mpr zero_le_one)
  rw [h₀] at hm₀
  rw [h₁] at hm₁
  have h₅ := abs_le.mp (hz' x hm₀).1
  have h₆ := abs_le.mp (hz' y hm₁).1
  rw [hx] at h₅
  change |r| ≤ optimum G * (D*T) + (M*R+optimum G) * Metric.diam (univ : Set Q) + M * H y
  rw [abs_le]
  constructor <;> linarith

theorem compare [CompactSpace Q] (hg : HasMinimizers Q) (hP : HasMinimizers P)
    (ht : Tight F M) (hM : 0 < M) (hT : 0 < T) (hD : 0 ≤ D) (hR : 0 < R)
    (hb : LipschitzWith R.toNNReal b) (hx : H x = 0)
    (hdiam : R * Metric.diam (univ : Set Q) ≤ T/4)
    {K : ℝ} (h : MidHeight H x T K) (hK : K*T ≤ 1/2)
    {z : P} (h₁ : Way F x y T (-(M*T))) (h₂ : Way F x z T (M*T)) :
    M*R ≤ 2*(D*R+1) * optimum (F.comp ⟨b,hb.continuous⟩) := by
  let N := optimum (F.comp ⟨b,hb.continuous⟩)
  have hn : 0 ≤ N := optimum_nonneg _ (A.foot x)
  have he₁ := A.estimate hg ht hM hT hD hR hb hx h₁
  have he₂ := A.estimate hg ht hM hT hD hR hb hx h₂
  rw [abs_neg,abs_of_pos (mul_pos hM hT)] at he₁
  rw [abs_of_pos (mul_pos hM hT)] at he₂
  have hsum : H y + H z ≤ T/2 :=
    (height_sum hP ht hM hT h₁ h₂ h hx).trans
      (by linarith [mul_le_mul_of_nonneg_right hK hT.le])
  have hv : M*T ≤ 2*N*D*T + 2*N*Metric.diam (univ : Set Q) := by
    unfold N
    linarith [mul_le_mul_of_nonneg_left hsum hM.le,mul_le_mul_of_nonneg_left hdiam hM.le]
  change M * R ≤ 2*(D*R+1) * N
  apply le_of_mul_le_mul_right _ hT
  linarith [mul_le_mul_of_nonneg_right hv hR.le,mul_le_mul_of_nonneg_left hdiam hn,
    mul_nonneg hn hT.le]
end Projection

end StationaryEnds.RiemannianAppendix.Cut.Calibration
