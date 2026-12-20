module

public import StationaryEnds.RiemannianAppendix.SpinGauge

/-!
# Alignment with a prescribed direction

The positive tangent isometry and metric normalization send a fixed
unit vector to vectors differing by less than a quarter turn. Their
connection integrals agree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface

variable {R : Ramp} {Y N M : Plane → E3} {Q : Plane → Basis2}
    {F : Plane → ℝ} {a b : ℤ} {z : Plane}
    {g : E3 → Bil3} (C : MetricConnection g)

def metricUnit (G : Bil3) (v : E3) := (√(G v v))⁻¹ • v

def metricField (g : E3 → Bil3) (Y M : Plane → E3) (z : Plane) :=
  metricUnit (g (Y z)) (M z)

def cosine (g : E3 → Bil3) (Y N M : Plane → E3) (z : Plane) :=
  g (Y z) (liftPair g Y N M z).1 (metricField g Y M z)

def sine (g : E3 → Bil3) (Y N M : Plane → E3) (z : Plane) :=
  g (Y z) (liftPair g Y N M z).2 (metricField g Y M z)

def aligned (g : E3 → Bil3) (Y N M : Plane → E3) (z : Plane) :=
  Surface.turn (liftPair g Y N M z) (cosine g Y N M z) (sine g Y N M z)

lemma metricUnit_unit {G : Bil3} {v : E3} (hv : 0 < G v v) :
    G (metricUnit G v) (metricUnit G v) = 1 := by
  have hs := sq_sqrt hv.le
  simp only [metricUnit,map_smul,smul_apply,smul_eq_mul]
  field_simp
  linarith

lemma ortho_turn {G : Bil3} {q : Basis2} (h : Ortho G q)
    {c s : ℝ} (hh : c^2+s^2 = 1) : Ortho G (Surface.turn q c s) := by
  constructor <;>
    simp only [Surface.turn,map_smul,map_add,smul_apply,smul_eq_mul,add_apply,
      h.aa,h.ab,h.ba,h.bb] <;> linarith

include C in
lemma polar_acute {q : Basis2} {n : E3} (h : Surface.Reference n q) (x : E3) :
    0 < g x (Surface.polar (g x) q).1 (metricUnit (g x) q.1) := by
  have hs := h.scale_pos C x
  have hd := h.positive_first C x
  have ha := h.area_pos C x
  have he := h.area_sq C x
  have hh : g x (raw (g x) q).1 q.1 =
      areaRatio (g x) q ^ 2 + areaRatio (g x) q * g x q.1 q.1 := by
    simp only [raw,map_smul,map_add,smul_apply,add_apply,smul_eq_mul,C.symm x q.2 q.1]
    linarith
  simp only [Surface.polar,Prod.smul_fst,metricUnit,map_smul,smul_apply,smul_eq_mul,hh]
  positivity

lemma metricUnit_tangent {u v : E3} (h : ⟪u,v⟫ = 0) (G : Bil3) :
    ⟪u,metricUnit G v⟫ = 0 := by rw [metricUnit,real_inner_smul_right,h,mul_zero]

include C in
lemma polar_expand {q : Basis2} {n : E3} (h : Surface.Reference n q) (x : E3)
    {v : E3} (hv : ⟪n,v⟫ = 0) :
    v = g x (Surface.polar (g x) q).1 v • (Surface.polar (g x) q).1 +
        g x (Surface.polar (g x) q).2 v • (Surface.polar (g x) q).2 := by
  apply (h.polar_ortho C x).expand
  apply tangent_expansion h.unit (h.polar_tangent _).1 (h.polar_tangent _).2 hv
  intro he
  have ht := h.polar_area C x
  rw [he,mul_zero] at ht
  exact zero_ne_one ht

include C in
lemma BandFrame.first (h : BandFrame R F N M) (hz : R.active (F z)) :
    (aligned g Y N M z).1 = metricField g Y M z :=
  (polar_expand C (h.reference hz) (Y z) (metricUnit_tangent (h.pair z hz).orth _)).symm

include C in
lemma BandFrame.circle (h : BandFrame R F N M) (hz : R.active (F z)) :
    cosine g Y N M z ^ 2 + sine g Y N M z ^ 2 = 1 := by
  have hp : 0 < g (Y z) (M z) (M z) := (h.reference hz).positive_first C _
  have hh : g (Y z) (metricField g Y M z) (metricField g Y M z) = 1 := metricUnit_unit hp
  conv_lhs at hh => lhs; rw [← h.first C hz]
  simp only [aligned,Surface.turn,map_add,map_smul,add_apply,smul_apply,smul_eq_mul] at hh
  unfold cosine sine at *
  linarith

include C in
lemma BandFrame.ortho (h : BandFrame R F N M) (hz : R.active (F z)) :
    Ortho (g (Y z)) (aligned g Y N M z) :=
  ortho_turn ((h.reference hz).polar_ortho C (Y z)) (h.circle C hz)

lemma BandFrame.second_perp (h : BandFrame R F N M) (hz : R.active (F z)) :
    ⟪N z,(aligned g Y N M z).2⟫ = 0 := by
  have hp := (h.reference hz).polar_tangent (g (Y z))
  simp only [aligned,Surface.turn,liftPair,Spin.lifted,inner_add_right,real_inner_smul_right,
    hp.1,hp.2,mul_zero,add_zero]

include C in
lemma BandFrame.metric_smooth (h : BandFrame R F N M) (hY : ContDiff ℝ 1 Y)
    (hz : R.active (F z)) : ContDiffAt ℝ 1 (metricField g Y M) z := by
  have hm := h.smooth z hz
  have hg := (C.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp z hY.contDiffAt
  have hp : 0 < g (Y z) (M z) (M z) := (h.reference hz).positive_first C _
  exact ((((hg.clm_apply hm).clm_apply hm).sqrt hp.ne').inv
    (sqrt_pos.mpr hp).ne').smul hm

include C in
lemma BandFrame.cs_smooth (h : BandFrame R F N M) (hY : ContDiff ℝ 1 Y)
    (hz : R.active (F z)) :
    ContDiffAt ℝ 1 (cosine g Y N M) z ∧ ContDiffAt ℝ 1 (sine g Y N M) z := by
  have hg := (C.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp z hY.contDiffAt
  have hp := h.lifted C hY hz
  have hm := h.metric_smooth C hY hz
  exact ⟨(hg.clm_apply hp.fst).clm_apply hm,(hg.clm_apply hp.snd).clm_apply hm⟩

include C in
lemma BandFrame.aligned_smooth (h : BandFrame R F N M) (hY : ContDiff ℝ 1 Y)
    (hz : R.active (F z)) : ContDiffAt ℝ 1 (aligned g Y N M) z := by
  obtain ⟨hc,hs⟩ := h.cs_smooth C hY hz
  have hq := h.lifted C hY hz
  exact ((hc.smul hq.fst).add (hs.smul hq.snd)).prodMk
    ((hs.neg.smul hq.fst).add (hc.smul hq.snd))

lemma BandFrame.cs_periodic (h : BandFrame R F N M) (hY : TorusMap Y) (g : E3 → Bil3) :
    TorusMap (cosine g Y N M) ∧ TorusMap (sine g Y N M) := by
  have hp := pairField_periodic h
  constructor <;> constructor
  · intro z; simp [cosine,metricField,liftPair,Spin.lifted,hY.1 z,hp.1 z,h.tangent.1 z]
  · intro z; simp [cosine,metricField,liftPair,Spin.lifted,hY.2 z,hp.2 z,h.tangent.2 z]
  · intro z; simp [sine,metricField,liftPair,Spin.lifted,hY.1 z,hp.1 z,h.tangent.1 z]
  · intro z; simp [sine,metricField,liftPair,Spin.lifted,hY.2 z,hp.2 z,h.tangent.2 z]

theorem BandFrame.flux_aligned (h : BandFrame R F N M) (hF : PeriodicLift F a b)
    (hY : ContDiff ℝ 1 Y) (hp : TorusMap Y) :
    R.flux F C Y (aligned g Y N M) = R.flux F C Y (liftPair g Y N M) := by
  obtain ⟨hc,hs⟩ := h.cs_periodic hp g
  exact flux_rotation C hF hY (fun _ hz => h.lifted C hY hz)
    (fun _ hz => (h.reference hz).polar_ortho C _) hc hs
    (fun _ hz => (h.cs_smooth C hY hz).1) (fun _ hz => (h.cs_smooth C hY hz).2)
    (fun _ hz => h.circle C hz) (fun _ _ => rfl)
    (.inl fun _ hz => (polar_acute C (h.reference hz) _).ne')

lemma BandFrame.aligned_apply (h : BandFrame R F N M) (hF : Continuous F)
    (hz : R.active (F z)) (v : Plane) :
    angular C Y (aligned g Y N M) z v =
      g (Y z) (aligned g Y N M z).2 (along C Y (metricField g Y M) z v) := by
  have he : (fun y => (aligned g Y N M y).1) =ᶠ[𝓝 z] metricField g Y M :=
    (hF.continuousAt.eventually (Ramp.near_active hz)).mono fun _ hy => h.first C hy
  rw [angular_apply,along_apply,along_apply,he.fderiv_eq,h.first C hz]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
