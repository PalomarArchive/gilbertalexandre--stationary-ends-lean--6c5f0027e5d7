module

public import StationaryEnds.RiemannianAppendix.CalibrationCost

/-!
# Uniform smoothing on sufficiently remote compact regions

The derivative estimates depend on a single exterior curvature bound
and fixed collar parameters. They are independent of the truncation,
the topology of the compact side and the choice of period.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Derivatives Blowdown MetricConnection GradientFlow Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {R a D w L M K κ c r₀ : ℝ}
    {g : E3 → Bil3} {C : MetricConnection g} {h : Physical μ Φ g}

def Prepared (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X) (D w L R K κ : ℝ) :=
  ∀ {S : Set X} (U : LengthDomain Φ S 1), Extension U o (margin D w L) (expansion D w L) →
    (∀ x ∈ S, R ≤ dist x o) → ∀ (F : C(U.Point,Circle)) (M : ℝ), 0 < M → Tight F M →
      ∃ (p : C(U.Point,ℝ)) (v : E3 → ℝ) (d : Stokes.Form E3),
        (∀ x, adjusted F p x = (v (Φ.symm (U.e x)) : Circle)) ∧
        Controlled C (Φ ⁻¹' S) v d (radius Φ o) (κ*M) K

variable [ProperSpace X]

omit [BorelSpace X] in
theorem prepare (h : Physical μ Φ g) {J : C.CurvatureTower}
    (hd : J.Decay Φ o r₀) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    ∃ K κ : ℝ, 0 < K ∧ 1 ≤ κ ∧ ∀ᶠ R in atTop, Prepared C Φ o D w L R K κ := by
  have hm := margin_pos hD hw hL
  have he := zero_lt_one.trans_le (expansion_ge D hw hL)
  obtain ⟨a,Q,ha,-,hQ,hj⟩ := VariableKernel.smoothing h hd hm
    (show margin D w L ≤ 1 from (min_le_left _ _).trans (by norm_num)) he
  obtain ⟨K,hK,hc⟩ := curved_exterior hd
  have hQ' := zero_lt_one.trans_le hQ
  have hF := factor_pos hQ' ha hK
  let κ := 1 + factor Q a K * expansion D w L
  have hκ : 1 ≤ κ := le_add_of_nonneg_right (mul_pos hF he).le
  refine ⟨K,κ,hK,hκ,?_⟩
  filter_upwards [hj,eventually_gt_atTop r₀,eventually_gt_atTop (0:ℝ)] with R hR ht ht'
  intro S U E hs F M hM hT
  obtain ⟨p,v,d,hp,hv⟩ := hR U E hs F M hM hT
  have hh (x : E3) (hx : x ∈ Φ ⁻¹' S) : 0 < dist (Φ x) o :=
    ht'.trans_le (hs _ hx)
  have h₁ (x : E3) (hx : x ∈ Φ ⁻¹' S) : Curved C x K (dist (Φ x) o) :=
    hc x (ht.trans_le (hs _ hx))
  refine ⟨p,v,d,hp,⟨?_,hv.1,(Φ.continuous.dist continuous_const).continuousOn,hh,
    mul_nonneg (zero_le_one.trans hκ) hM.le,hK.le,?_,h₁⟩⟩
  · rw [← Φ.image_symm]
    exact U.compact.image Φ.symm.continuous
  · intro x hx u hu
    refine (regular_bounds h hv ha hQ' (mul_pos hM he) hK hx (hh x hx) (h₁ x hx) hu).enlarge
      ?_ (hh x hx) le_rfl
    unfold κ
    linarith

def loss (D w L κ : ℝ) := κ * (2*(stretchFactor D w L+1))

theorem loss_ge (hw : 0 < w) (hL : 0 < L) (hκ : 1 ≤ κ) : 1 ≤ loss D w L κ := by
  have ht := stretchFactor_ge hw hL D
  exact one_le_mul_of_one_le_of_one_le hκ (by linarith)

def smallDiameter (D w L κ : ℝ) :=
  min (windowSize D w L/4) (FaceBounds.thresholdSize (loss D w L κ) D w L)

theorem smallDiameter_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) (hκ : 1 ≤ κ) :
    0 < smallDiameter D w L κ :=
  lt_min (div_pos (window_pos hD hw hL) (by norm_num))
    (FaceBounds.thresholdSize_pos (zero_lt_one.trans_le (loss_ge hw hL hκ)) hD hw hL)

variable [LocallyConnectedSpace X] [PreconnectedSpace X]
    {T : RegularCut o R a D w} {P : Side T.core} {B : MetricFace C Φ μ P}

theorem calibrate [CompactSpace B.Point]
    (Q : Controls g Φ D L) (hb : T.Bounds C Φ L) (U : LengthDomain Φ (closure P.U) 1)
    (Y : OrientedFace B c) (hc : c < 0) (hk : Bornology.IsBounded P.U)
    (hr : ∀ z, Φ z ∈ closure P.U → ∀ v, 0 ≤ C.ricci z v)
    (hf : frontier (closure P.U) = frontier P.U)
    (hs : ∀ x ∈ closure P.U, R ≤ dist x o) (hκ : 1 ≤ κ)
    (E : Extension U o (margin D w L) (expansion D w L)) (hp : Prepared C Φ o D w L R K κ)
    (hdiam : Metric.diam (univ : Set B.Point) ≤ smallDiameter D w L κ) :
    ∃ (M : ℝ) (F : C(U.Point,Circle)) (v : E3 → ℝ) (d : Stokes.Form E3)
        (Z : OrientedFace B c),
      0 < M ∧ Interior B v d M K ∧
      (∀ x : B.Point, onFace B U F x = (v x.x : Circle)) ∧
      (∀ z, (v (Z.A.u z) : Circle) = (z.1 : Circle)) ∧
      ∀ x, Φ x ∈ frontier P.U → ∀ u, Spin.Representative d x u →
        Bounds C u x (2*loss D w L κ*M) R ∧
          M/(2*loss D w L κ) ≤ Surface.gradNorm C (threshold T Φ) u x := by
  obtain ⟨hδ,hδ'⟩ := le_min_iff.mp hdiam
  obtain ⟨F,M,hM,hT,hF,hL⟩ := primitive_control U Y Q hb hc hk hr hf hδ
  obtain ⟨p,v,d,he,H⟩ := hp U E hs F M hM hT
  let F' := adjusted F p
  let q := p.comp ⟨face_base U B,(face_base_lip U B).continuous⟩
  have he' (x : B.Point) : adjusted (onFace B U F) q x = (v x.x : Circle) := by
    change adjusted F p (face_base U B x) = _
    rw [he,face_base_e U x,Φ.symm_apply_apply]
  have hl := loss_ge (D := D) B.regular Q.L_pos hκ
  have hx := zero_lt_one.trans_le hκ
  have hM' := mul_pos hx hM
  have hk' : κ*M*R ≤ loss D w L κ * optimum (onFace B U F) := by
    unfold loss
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hL hx.le
  have HF := face_bounds (B := B) H hs
  have hh (x : E3) (hz : Φ x ∈ frontier P.U) (u : E3 → ℝ)
      (hu : Spin.Representative d x u) :
      κ*M/(2*loss D w L κ) ≤ Surface.gradNorm C (threshold T Φ) u x :=
    HF.lower Q hb q he' (zero_lt_one.trans_le hl) hk' hδ' hz hu
  obtain ⟨Z,hZ⟩ := oriented_angles U Y (preserved U Y hF p) H.smooth he
    (fun x hz u hu => lt_of_lt_of_le
      (div_pos hM' (by linarith)) (hh x hz u hu))
  refine ⟨κ*M,F',v,d,Z,hM',H,he',hZ,fun x hz u hu => ⟨?_,hh x hz u hu⟩⟩
  exact (HF.derivatives x hz u hu).enlarge
    (le_mul_of_one_le_left hM'.le (by linarith)) B.scale le_rfl

end StationaryEnds.RiemannianAppendix.Cut.Calibration
