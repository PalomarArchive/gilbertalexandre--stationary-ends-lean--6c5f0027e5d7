module

public import StationaryEnds.RiemannianAppendix.ContinuousIntersection

/-!
# A unimodular frame for a primitive torus class

An integral Bézout relation gives a unit transverse translation.
The other column generates all integral translations in a level.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut.Primitive

def Invariant {E : Type*} (f : Plane → E) := ∀ z w, flatTorus.φ z = flatTorus.φ w → f z = f w

theorem representative (z : Plane) :
    ∃ p ∈ square, flatTorus.φ z = flatTorus.φ p := by
  let p : Plane := (Int.fract z.1,Int.fract z.2)
  have he : z = p + ((⌊z.1⌋:ℝ),(⌊z.2⌋:ℝ)) := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,p,Int.fract,sub_add_cancel]
  exact ⟨p,⟨⟨Int.fract_nonneg _,Int.fract_nonneg _⟩,
    ⟨(Int.fract_lt_one _).le,(Int.fract_lt_one _).le⟩⟩,
    (congrArg flatTorus.φ he).trans (flatTorus.integer_shift _ _ _)⟩

namespace Invariant

variable {E : Type*} {f : Plane → E}

theorem of_axes (h₁ : Function.Periodic f (1,0)) (h₂ : Function.Periodic f (0,1)) :
    Invariant f := by
  intro x y he
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers x y he
  have hh : ((i:ℝ),(j:ℝ)) = i • ((1,0):Plane) + j • ((0,1):Plane) := by
    ext <;> simp [zsmul_eq_mul]
  rw [hh,(h₁.zsmul i).add_period (h₂.zsmul j)]

theorem bound [SeminormedAddCommGroup E] (h : Invariant f) (hf : Continuous f) :
    ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (show IsCompact square from isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨M,fun z => ?_⟩
  obtain ⟨p,hp,he⟩ := representative z
  rw [h _ _ he]
  exact hM _ hp

theorem lower {f : Plane → ℝ} (h : Invariant f) (hf : Continuous f) (hp : ∀ z, 0 < f z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, ε ≤ f z := by
  obtain ⟨p,_,hm⟩ := (show IsCompact square from isCompact_Icc).exists_isMinOn
    ⟨0,by exact ⟨le_rfl,⟨zero_le_one,zero_le_one⟩⟩⟩ hf.continuousOn
  refine ⟨f p,hp p,fun z => ?_⟩
  obtain ⟨q,hq,he⟩ := representative z
  rw [h _ _ he]
  exact hm hq

end Invariant

variable {F : Plane → ℝ} {a b : ℤ}

theorem linear_shift (h : PeriodicLift F a b) (z : Plane) (i j : ℤ) :
    F (z + ((i:ℝ),(j:ℝ))) = F z + (i*a+j*b : ℤ) := by
  let f (z : Plane) := F z - z.1*a - z.2*b
  have he : Invariant f := by
    apply Invariant.of_axes
    · intro x
      simp only [f,h.first,Prod.fst_add,Prod.snd_add]
      ring
    intro x
    simp only [f,h.second,Prod.fst_add,Prod.snd_add]
    ring
  have hh := he _ _ (flatTorus.integer_shift z i j)
  unfold f at hh
  simp only [Prod.fst_add,Prod.snd_add] at hh
  push_cast
  linarith

theorem slope_invariant (h : PeriodicLift F a b) : Invariant (fderiv ℝ F) :=
  Invariant.of_axes (PeriodicLift.derivative_shift h.first) (PeriodicLift.derivative_shift h.second)


structure Frame (F : Plane → ℝ) where
  e : Plane
  k : Plane
  advance : ∀ z, F (z + e) = F z + 1
  stay : ∀ z, F (z + k) = F z
  first : ∀ z, flatTorus.φ (z + e) = flatTorus.φ z
  second : ∀ z, flatTorus.φ (z + k) = flatTorus.φ z
  nonzero : k ≠ 0
  span : ∀ x y, flatTorus.φ x = flatTorus.φ y → ∃ i j : ℤ, y = x + i • e + j • k

theorem frame (h : PeriodicLift F a b) (hab : IsCoprime a b) : Nonempty (Frame F) := by
  obtain ⟨r,s,hr⟩ := hab
  refine ⟨⟨(r,s),((-b:ℤ),a),fun z => ?_,fun z => ?_,
    fun _ => flatTorus.integer_shift _ _ _,fun _ => flatTorus.integer_shift _ _ _,?_,?_⟩⟩
  · rw [linear_shift h,hr,Int.cast_one]
  · rw [linear_shift h,show -b * a + a * b = 0 by ring,Int.cast_zero,add_zero]
  · intro he
    have ha : (a:ℝ) = 0 := congrArg Prod.snd he
    have hb : ((-b:ℤ):ℝ) = 0 := congrArg Prod.fst he
    have ha' : a = 0 := by exact_mod_cast ha
    have hb' : -b = 0 := by exact_mod_cast hb
    simp [ha',neg_eq_zero.mp hb'] at hr
  intro x y he
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers x y he
  refine ⟨i*a+j*b,j*r-i*s,?_⟩
  have h : (r:ℝ)*a+s*b = 1 := by exact_mod_cast hr
  ext <;> simp [zsmul_eq_mul]
  · linear_combination -(i:ℝ) * h
  · linear_combination -(j:ℝ) * h

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
