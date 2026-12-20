module

public import StationaryEnds.RiemannianAppendix.FaceAngles

/-!
# Angular area from the induced metric

The Gram determinant of the periodic immersion is positive by
injectivity of its derivative. The metric torus therefore comes
with the physical rescaled area density in its angular coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)

def du (z : Plane) := fderiv ℝ A.u z (1,0)

def dv (z : Plane) := fderiv ℝ A.u z (0,1)

def gram2 (g : E3 → Bil3) (z : Plane) :=
  g (A.u z) (A.du z) (A.du z) * g (A.u z) (A.dv z) (A.dv z) -
    g (A.u z) (A.du z) (A.dv z) ^ 2

def element (g : E3 → Bil3) (z : Plane) := √(A.gram2 g z) / R^2

theorem gram_pos (C : MetricConnection g) (z : Plane) : 0 < A.gram2 g z := by
  let x := A.u z
  let v := A.du z
  let u := A.dv z
  have hv : v ≠ 0 := by
    intro he
    have h : ((1,0):Plane) = 0 := A.immersion z (he.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h)
  have hp : 0 < g x v v := C.pos _ _ hv
  have hn : g x v v • u - g x v u • v ≠ 0 := by
    intro he
    have h : g x v v • ((0,1):Plane) = g x v u • ((1,0):Plane) := by
      apply A.immersion z
      rw [map_smul,map_smul]
      exact sub_eq_zero.mp he
    have h' := congrArg Prod.snd h
    simp at h'
    exact hp.ne' h'
  have hh := C.pos x _ hn
  have he : 0 < g x v v * (g x v v * g x u u - g x v u ^ 2) := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,C.symm x u v] at hh
    exact hh.trans_eq (by ring)
  exact pos_of_mul_pos_right he hp.le

theorem regular (C : MetricConnection g) : Continuous (A.element g) := by
  have hd := A.smooth.continuous_fderiv (by simp)
  have hc := C.smooth.continuous.comp A.smooth.continuous
  have ha : Continuous A.du := hd.clm_apply continuous_const
  have hb : Continuous A.dv := hd.clm_apply continuous_const
  exact ((((hc.clm_apply ha).clm_apply ha).mul
    ((hc.clm_apply hb).clm_apply hb)).sub
      (((hc.clm_apply ha).clm_apply hb).pow 2)).sqrt.div_const _

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

def surface : AngularSurface where
  T := B.Point
  e := (A.chart B).symm
  meridian := A.meridian B
  longitude := A.longitude B
  density := A.element g
  regular := A.regular C
  positive z := div_pos (Real.sqrt_pos.mpr (A.gram_pos C z)) (pow_pos B.scale 2)

def ambient (x : (A.surface B).T) : X := Φ (MetricFace.Point.x (_B := B) x)

theorem ambient_chart (z : Plane) :
    A.ambient B ((A.surface B).e.symm (flatTorus.φ z)) = Φ (A.u z) :=
  congrArg Φ (A.chart_value B z)

theorem ambient_dist (x y : (A.surface B).T) :
    dist x y = T.distance g Φ (A.ambient B x) (A.ambient B y) := rfl

theorem ambient_range : range (A.ambient B) = frontier P.U := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact MetricFace.Point.mem p
  intro hx
  obtain ⟨z,rfl⟩ := A.image.symm.subset hx
  exact ⟨_,A.ambient_chart B z⟩

end Cut.Angles

end StationaryEnds.RiemannianAppendix
