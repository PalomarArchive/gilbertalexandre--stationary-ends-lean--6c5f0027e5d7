module

public import StationaryEnds.RiemannianAppendix.CalibrationInterior
public import StationaryEnds.RiemannianAppendix.DetectionTheory
public import StationaryEnds.RiemannianAppendix.FiberSystole
public import StationaryEnds.RiemannianAppendix.GeodesicComparison

/-!
# Period detection on every sufficiently small compact-side torus

The circle phase with primitive periods is smoothed at the local
distance scale. The angular estimate controls its interior cost.
A short essential loop with zero period would make this cost smaller
than the fixed topological lower bound.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Derivatives Blowdown MetricConnection Truncation GradientFlow

private theorem collision {M N K H Q A V R b l : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hK : 0 < K) (hH : 0 < H) (hQ : 0 < Q)
    (hm : V ≤ Q * R * A)
    (hc : Real.pi^2 ≤ N * ((1+H)*M*R*A + ((3+K)*M)*V))
    (ha : M*R*A ≤ b*l) :
    Real.pi^2 ≤ N*(1+H+(3+K)*Q)*b*l := by
  calc
    _ ≤ N * ((1+H)*M*R*A + ((3+K)*M)*(Q*R*A)) :=
      hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hm (by positivity)) _) hN.le)
    _ = N*(1+H+(3+K)*Q)*(M*R*A) := by ring
    _ ≤ N*(1+H+(3+K)*Q)*(b*l) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {r₀ : ℝ}
    {g : E3 → Bil3} {C : MetricConnection g}
    [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]


/-- The compact-side obstruction from the coarse metric hypotheses
alone. In particular neither a boundary-value PDE nor a lower bound
on the volume ratio enters this result. -/
theorem detection (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    {J₀ : C.CurvatureTower} (hd : J₀.Decay Φ o r₀) (hr : 0 ≤ r₀)
    (hv : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀)
    (hRic : ∀ x, r₀ < dist (Φ x) o → ∀ v, 0 ≤ C.ricci x v)
    (σ : Averages X) : DetectionTheory C h o r₀ σ := by
  intro a D L w _ hD hL hw _
  let Q : Controls g Φ D L := ⟨hD,hL,ha⟩
  obtain ⟨K,κ,hK,hκ,hPrep⟩ := prepare h hd hD hw hL
  obtain ⟨N,hN,hSpin⟩ := Spin.compact_estimate
  have h₀ := loss_ge (D := D) hw hL hκ
  obtain ⟨b,hb,δ,hδ,hFiber⟩ := Fiber.systole (o := o) (C := C) (Φ := Φ) (μ := μ)
    (K := 2*loss D w L κ) (by linarith) hD hw hL
  obtain ⟨hSeg,hDil⟩ := pole_estimates h hv
  obtain ⟨P,hP,hPole⟩ := Narrow.mass_bound hDil hSeg hr
  let T := P * tubeFactor D w L / (faceWidth D w L)^2
  have hT : 0 < T := div_pos (mul_pos hP (tubeFactor_pos hw hD L))
    (pow_pos (faceWidth_pos hD hw hL) 2)
  have hH := speedFactor_pos hD hw hL
  let B := N*(1+speedFactor D w L+(3+K)*T)*b
  have hB : 0 < B := by unfold B; positivity
  let m := min (min δ (smallDiameter D w L κ)) (faceWidth D w L)
  have hm : 0 < m := lt_min (lt_min hδ (smallDiameter_pos hD hw hL hκ))
    (faceWidth_pos hD hw hL)
  refine ⟨min (m/4) (Real.pi^2/(2*B)),lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [far_decade hPrep,far_decade hPole,
    far_decade (eventually_gt_atTop r₀)] with n hn hmass hfar
  intro A G J hne Y c hc hdiam
  let _ : CompactSpace (J.face none).Point := (Y.A.surface (J.face none)).compact
  have hsmall : Metric.diam (univ : Set (J.face none).Point) ≤ m := by
    exact hdiam.trans (by linarith [(le_min_iff.mp hc.2).1])
  have hcut : c ≤ δ := by
    have he : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    linarith [(le_min_iff.mp hc.2).1]
  obtain ⟨hx,hW⟩ := le_min_iff.mp hsmall
  obtain ⟨hδ',hX⟩ := le_min_iff.mp hx
  have hSpeed : J.speed none < 0 := by
    rw [Truncation.speed,Truncation.direction,neg_mul,one_mul]
    exact neg_lt_zero.mpr (div_pos (width_pos hw) (by norm_num))
  let U := region J Q hne
  have hk : Bornology.IsBounded J.P.U :=
    (J.E.compact_side J.k J.P hne).isBounded.subset subset_closure
  have hR (x : X) (hx : x ∈ closure J.P.U) := (far_region J hx).le
  let E := project (J.face none) Q (A.bounds J.k) U (frontier_side J) rfl rfl
  obtain ⟨M,F,v,d,Z,hM,H,he,hZ,hJet⟩ := calibrate (B := J.face none) Q (A.bounds J.k) U Y hSpeed hk
    (fun x hx => hRic x ((hfar J.k).trans_le (hR _ hx))) (frontier_side J) hR hκ E (hn J.k) hX
  have hface := face_bounds (B := J.face none) H hR
  let atlas := A.A J.k J.P
  have hcost := cost_bound Q (A.bounds J.k) H hR Z hSpeed hk hZ atlas hN (hSpin C)
  have hV := radialMass_le J Q hne hW hP (hmass J.k)
  have hshort := hFiber (J.face none) atlas (A.bounds J.k) Y.A Z.A
    (onFace (J.face none) U F) v d hM hδ' hface.smooth he hZ hJet
  apply detects U Y c F
  intro γ hl hγ hw'
  have hA := hshort γ (hl.trans hcut) hγ hw'
  have hq : Real.pi^2 ≤ B*c :=
    (collision hM hN hK hH hT hV hcost hA).trans (mul_le_mul_of_nonneg_left hl hB.le)
  have hε := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (le_min_iff.mp hc.2).2
  linarith only [hq,hε,pow_pos Real.pi_pos 2]

theorem detection_intrinsic (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    {J : C.CurvatureTower} (hd : J.Decay Φ o r₀) (hr : 0 ≤ r₀)
    (hRic : ∀ x, r₀ < dist (Φ x) o → ∀ v, 0 ≤ C.ricci x v) :
    ∀ σ : Averages X, DetectionTheory C h o r₀ σ := by
  refine detection h ha hd hr ?_ hRic
  intro x
  obtain ⟨A⟩ := Exponential.nonempty h C x
  exact ⟨A.radialMap h (A.reaches h ha),A.variations h (A.reaches h ha) hRic⟩

end StationaryEnds.RiemannianAppendix.Cut.Calibration
