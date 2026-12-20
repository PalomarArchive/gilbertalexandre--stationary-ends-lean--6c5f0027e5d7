module

public import StationaryEnds.Completeness.AuxiliaryMetric
public import StationaryEnds.Completeness.IntrinsicLength
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import StationaryEnds.RiemannianAppendix.FlowJacobian

/-!
# The intrinsic distance and volume of a smooth positive metric

The coordinate metric defines an actual Riemannian bundle. Its
Riemannian path distance is finite by the length of a segment and
induces the original topology. The distance agrees with the infimum
over admissible curves. The metric volume is the pushforward of the
coordinate density and is positive on open sets and finite on compacts.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section


variable {g : E3 → Bil3} (C : MetricConnection g)

set_option backward.isDefEq.respectTransparency false in
/-- The metric on the actual tangent spaces of the coordinate manifold. -/
def riemannian :
    ContMDiffRiemannianMetric 𝓘(ℝ,E3) ∞ E3 (fun x : E3 => TangentSpace 𝓘(ℝ,E3) x) where
  inner x := g x
  symm := C.symm
  pos := C.pos
  isVonNBounded x := by
    obtain ⟨M,hM,hb⟩ := C.velocity_bound (isCompact_singleton (x:=x))
    change IsVonNBounded ℝ {v : E3 | g x v v < 1}
    refine (NormedSpace.isVonNBounded_closedBall ℝ E3 M).subset ?_
    intro v hv
    have ht : Real.sqrt (g x v v) ≤ 1 := by
      exact (Real.sqrt_le_sqrt (show g x v v < 1 from hv).le).trans (by simp)
    exact mem_closedBall_zero_iff.mpr
      ((hb x (mem_singleton _) v).trans (mul_le_of_le_one_right hM ht))
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    convert! C.smooth.contMDiff x
    ext v w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,TangentSpace]

abbrev fiber := fun x : E3 => TangentSpace 𝓘(ℝ,E3) x

def distance (x y : E3) : ℝ≥0∞ :=
  letI : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  riemannianEDist 𝓘(ℝ,E3) x y

def length (q : ℝ → E3) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  pathELength 𝓘(ℝ,E3) q a b

@[instance_reducible] def emetric : EMetricSpace E3 :=
  letI : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E3 fiber :=
    ⟨⟨(riemannian C).inner,(riemannian C).contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ,E3) E3

theorem length_eq_lintegral (q : ℝ → E3) (a b : ℝ) :
    length C q a b = ∫⁻ t in Icc a b,
      ENNReal.ofReal (Real.sqrt (g (q t) (deriv q t) (deriv q t))) := by
  let : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  rw [length,pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [← ofReal_norm,norm_eq_sqrt_real_inner,mfderiv_eq_fderiv]
  rfl

theorem length_eq {q : ℝ → E3} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 q x) :
    length C q a b = ENNReal.ofReal
      (∫ t in a..b, Real.sqrt (g (q t) (deriv q t) (deriv q t))) := by
  have hi : IntegrableOn (fun t => Real.sqrt (g (q t) (deriv q t) (deriv q t)))
      (Icc a b) volume := (Physical.speed_cont C.smooth.continuous
    (Completeness.admissible_of_smooth hd)).integrableOn_compact isCompact_Icc
  rw [length_eq_lintegral,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.sqrt_nonneg _)]

theorem distance_le {q : ℝ → E3} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 q x) :
    distance C (q a) (q b) ≤ ENNReal.ofReal
      (∫ t in a..b, Real.sqrt (g (q t) (deriv q t) (deriv q t))) := by
  let : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  rw [← length_eq C hab hd]
  refine riemannianEDist_le_pathELength ?_ rfl rfl hab
  exact (show ContDiffOn ℝ 1 q (Icc a b) from fun x hx =>
    (hd x hx).contDiffWithinAt).contMDiffOn

theorem distance_finite (x y : E3) : distance C x y ≠ ⊤ := by
  let q (t : ℝ) := x + t • (y-x)
  have hs : ContDiff ℝ 1 q := by unfold q; fun_prop
  have h := distance_le C zero_le_one (q:=q) (fun _ _ => hs.contDiffAt)
  rw [show q 0 = x by simp [q],show q 1 = y by simp [q]] at h
  exact ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)

theorem distance_comm (x y : E3) : distance C x y = distance C y x := by
  let : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  exact riemannianEDist_comm

theorem distance_approx {x y : E3} {r : ℝ} (hr : 0 < r)
    (hd : distance C x y < ENNReal.ofReal r) :
    ∃ q u : ℝ → E3, IndexForm.Admissible 0 1 q u ∧ q 0 = x ∧ q 1 = y ∧
      (∫ t in (0:ℝ)..1, Real.sqrt (g (q t) (u t) (u t))) < r := by
  let : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  obtain ⟨q,hx,hy,hc,hh,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hd zero_lt_one
  have he : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 q t :=
    fun _ _ => hc.contDiff.contDiffAt
  refine ⟨q,deriv q,Completeness.admissible_of_smooth he,hx,hy,?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff hr,← length_eq C zero_le_one he]
  exact hh

@[instance_reducible] def metric : MetricSpace E3 :=
  @EMetricSpace.toMetricSpace E3 (emetric C) (distance_finite C)

/-- A copy of coordinate space carrying the intrinsic distance. -/
def Space {g : E3 → Bil3} (_ : MetricConnection g) := E3

instance : MetricSpace (Space C) := metric C
instance : MeasurableSpace (Space C) := borel _
instance : BorelSpace (Space C) := ⟨rfl⟩

def chart : E3 ≃ₜ Space C where
  toEquiv := Equiv.refl E3
  continuous_toFun := (continuous_id (X:=E3))
  continuous_invFun := (continuous_id (X:=E3))

theorem chart_dist (x y : E3) : dist (chart C x) (chart C y) = (distance C x y).toReal := rfl

def measure : Measure (Space C) := Completeness.chartVolume (chart C) g

theorem physical : Physical (measure C) (chart C) g := by
  refine ⟨C.smooth,C.symm,C.pos,?_,fun K hK => Completeness.volume_formula (chart C)
    C.smooth.continuous hK⟩
  intro q hd
  rw [chart_dist,distance_comm]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (distance_le C zero_le_one hd)
  rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Real.sqrt_nonneg _))] at h

theorem approximates : LengthApprox (chart C) g := by
  intro x y r hr
  obtain ⟨x,rfl⟩ := (chart C).surjective x
  obtain ⟨y,rfl⟩ := (chart C).surjective y
  have hr' := dist_nonneg.trans_lt hr
  rw [chart_dist] at hr
  have ht : distance C x y < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (distance_finite C x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr').mpr hr
  obtain ⟨q,u,ha,hx,hy,hb⟩ := distance_approx C hr' ht
  exact ⟨q,u,ha,congrArg (chart C) hx,congrArg (chart C) hy,hb⟩

theorem intrinsic_distance (x y : E3) : Completeness.intrinsic g x y = distance C x y := by
  rw [Completeness.intrinsic_eq_dist (physical C) (approximates C),chart_dist,
    ENNReal.ofReal_toReal (distance_finite C _ _)]

instance : NoncompactSpace (Space C) := inferInstanceAs (NoncompactSpace E3)
instance : LocallyConnectedSpace (Space C) := inferInstanceAs (LocallyConnectedSpace E3)
instance : PreconnectedSpace (Space C) := inferInstanceAs (PreconnectedSpace E3)

instance : IsFiniteMeasureOnCompacts (measure C) := by
  refine ⟨fun K hK => ?_⟩
  have hs : IsCompact ((chart C) ⁻¹' K) := by
    rw [← (chart C).image_symm]
    exact hK.image (chart C).symm.continuous
  have hi : IntegrableOn (fun x => density (g x)) ((chart C) ⁻¹' K) volume :=
    (density_continuous.comp C.smooth.continuous).continuousOn.integrableOn_compact hs
  rw [measure,Completeness.chartVolume,Measure.map_apply (chart C).continuous.measurable
    hK.measurableSet,withDensity_apply _ hs.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_lt_top

instance : (measure C).IsOpenPosMeasure := by
  refine ⟨fun U hu hU => ?_⟩
  have hd : Measurable (fun x => ENNReal.ofReal (density (g x))) :=
    (density_continuous.comp C.smooth.continuous).measurable.ennreal_ofReal
  have he : {x | ENNReal.ofReal (density (g x)) ≠ 0} = univ :=
    eq_univ_of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr
      (Evolutions.FullFlow.density_pos C x)
  rw [measure,Completeness.chartVolume,Measure.map_apply (chart C).continuous.measurable
    hu.measurableSet,Ne,withDensity_apply_eq_zero hd,he,univ_inter]
  exact (hu.preimage (chart C).continuous).measure_ne_zero volume
    (hU.preimage (chart C).surjective)

end

end StationaryEnds.Completion.Geometry
