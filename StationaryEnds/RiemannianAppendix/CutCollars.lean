module

public import StationaryEnds.RiemannianAppendix.CutFlow
public import StationaryEnds.RiemannianAppendix.SurfaceCost

/-!
# Area and genus of a regular cut

Work in the rescaled metric and use an adapted orthonormal frame,
with the last vector normal to the level. The flow volume density
satisfies a scalar Liouville equation whose coefficient depends only
on the Hessian and gradient. Integrating its logarithmic derivative
bounds the area by the volume of the disjoint tubes. A separate
application of the Gauss equation then forces genus one at collapse.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable {o : X} {R a D w L : ℝ} {C : RegularCut o R a D w}

/-- A single closed orientable face with its induced area and Gauss
curvature, parametrized without multiplicity. -/
structure Face {A : Set X} (P : Side A) extends Surface where
  e : S → X
  embed : MeasurableEmbedding e
  image : range e = frontier P.U
  positive : 0 < area.real univ
  one : n = 1
  closed : ∀ i, boundary i = 0
  empty : IsEmpty Γ

namespace Face

variable {A : Set X} {P : Side A} (T : Face P)

def measure := T.area.real univ

def IsTorus : Prop := ∀ i, T.genus i = 1

theorem mem (x : T.S) : T.e x ∈ frontier P.U := T.image ▸ mem_range_self x

theorem torus {M : ℝ} (hK : ∀ x, |T.K x| ≤ M)
    (hsmall : M * T.measure < 4 * π) : T.IsTorus := by
  have := T.empty
  intro i
  refine T.genus_one hK (fun t => isEmptyElim t) (by rw [show (univ : Set T.Γ) = ∅ from eq_empty_of_forall_notMem (fun x => isEmptyElim x),measureReal_empty]) hsmall ?_
  unfold Surface.χ
  rw [Fintype.sum_eq_single i, T.closed]
  · simp
  · intro j hn
    have h := T.one
    omega

def product (w : ℝ) := (volume.restrict (Icc (-width w) (width w))).prod T.area

theorem product_size (hw : 0 < w) : (T.product w).real univ = 2 * width w * T.measure := by
  have h := width_pos hw
  unfold product
  rw [← univ_prod_univ,measureReal_prod_prod,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  unfold measure
  ring

end Face

def divBound (D w L : ℝ) := 3 * L * (10 * D / w)^2

def secBound (D w L : ℝ) := L + 2 * L^2 * (10 * D / w)^2

def volumeDensity (D w L : ℝ) := 1 / (L * exp (divBound D w L * width w))

def areaFactor (D w L : ℝ) := 2 * width w * volumeDensity D w L

theorem areaFactor_pos (hw : 0 < w) (hL : 0 < L) (D : ℝ) : 0 < areaFactor D w L := by
  have := width_pos hw
  unfold areaFactor volumeDensity
  positivity

theorem secBound_pos (hL : 0 < L) (D w : ℝ) : 0 < secBound D w L := by
  unfold secBound
  positivity

/-- Local tensor and change-of-variables identities for the regular
flow. The Hessian data are in the frame tangent, tangent, normal. -/
structure Collars (μ : Measure X) (C : RegularCut o R a D w) (L : ℝ) extends Flow C where
  T : ∀ P : Side C.core, Face P
  sec : X → ℝ
  h : X → Fin 3 → Fin 3 → ℝ
  grad : ∀ x ∈ frontier C.core, C.q x ≤ L
  ambient : ∀ x ∈ frontier C.core, |sec x| ≤ L
  hessian : ∀ x, |C.f o x - C.t| ≤ w / 20 → ∀ i j, |h x i j| ≤ L
  gauss : ∀ P z, let x := (T P).e z
    (T P).K z = sec x + (h x 0 0 * h x 1 1 - h x 0 1 ^ 2) / C.q x ^ 2
  J : X → ℝ → ℝ
  initial : ∀ x ∈ frontier C.core, J x 0 = 1 / C.q x
  positive : ∀ x ∈ frontier C.core, ∀ s, |s| ≤ width w → 0 < J x s
  evolve : ∀ x ∈ frontier C.core, ∀ s, |s| ≤ width w → let y := H s x
    HasDerivAt (J x) (((h y 0 0 + h y 1 1 - h y 2 2) / C.q y ^ 2) * J x s) s
  integrable : ∀ P, Integrable (fun z => J ((T P).e z.2) z.1) ((T P).product w)
  change : ∀ P, μ.real (toFlow.tube P) / R^3 =
    ∫ z, J ((T P).e z.2) z.1 ∂(T P).product w

namespace Collars

variable (B : Collars μ C L) (hw : 0 < w) (hD : 0 < D) (hL : 0 < L)

include hw hD

theorem gradient {x : X} (hx : |C.f o x - C.t| ≤ w / 20) :
    0 < C.q x ∧ 1 / C.q x ≤ 10 * D / w := by
  have h := C.band _ hx
  have hq : 0 < C.q x := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hD.le]
  exact ⟨hq,(div_le_div_iff₀ hq hw).mpr (by linarith)⟩

theorem inverse_square {x : X} (hx : |C.f o x - C.t| ≤ w / 20) :
    1 / C.q x ^ 2 ≤ (10 * D / w)^2 := by
  obtain ⟨hp,hi⟩ := gradient hw hD hx
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hi 2

include hL

theorem divergence {x : X} (hx : |C.f o x - C.t| ≤ w / 20) :
    |(B.h x 0 0 + B.h x 1 1 - B.h x 2 2) / C.q x ^ 2| ≤ divBound D w L := by
  have hh := B.hessian x hx
  have hnorm : |B.h x 0 0 + B.h x 1 1 - B.h x 2 2| ≤ 3*L := by
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (B.h x 0 0) (B.h x 1 1),hh 0 0,hh 1 1,hh 2 2]
  rw [abs_div,abs_of_nonneg (sq_nonneg (C.q x)),div_eq_mul_one_div]
  exact mul_le_mul hnorm (inverse_square hw hD hx) (by positivity) (by positivity)

variable [BorelSpace X] [LocallyConnectedSpace X] (hR : 0 < R)

include hR

theorem curvature (P : Side C.core) (z : (B.T P).S) :
    |(B.T P).K z| ≤ secBound D w L := by
  let x := (B.T P).e z
  have hx : x ∈ frontier C.core := P.frontier_subset (C.closed hR) ((B.T P).mem z)
  have he : |C.f o x - C.t| ≤ w / 20 := by
    rw [C.boundary hR hx,sub_self,abs_zero]
    positivity
  have hh := B.hessian _ he
  have hnorm : |B.h x 0 0 * B.h x 1 1 - B.h x 0 1 ^ 2| ≤ 2 * L^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_pow]
    have h₁ := mul_le_mul (hh 0 0) (hh 1 1) (abs_nonneg _) hL.le
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hh 0 1) 2
    linarith
  rw [B.gauss]
  refine (abs_add_le _ _).trans (add_le_add (B.ambient _ hx) ?_)
  rw [abs_div,abs_of_nonneg (sq_nonneg (C.q x)),div_eq_mul_one_div]
  exact mul_le_mul hnorm (inverse_square hw hD he) (by positivity) (by positivity)

theorem density {x : X} (hx : x ∈ frontier C.core) {s : ℝ} (hs : |s| ≤ width w) :
    volumeDensity D w L ≤ B.J x s := by
  let I := Icc (-width w) (width w)
  let d := fun y => (B.h y 0 0 + B.h y 1 1 - B.h y 2 2) / C.q y ^ 2
  let f := fun s => log (B.J x s)
  have hd : ∀ t ∈ I, HasDerivAt f (d (B.H t x)) t := by
    intro t ht
    have hpos := B.positive x hx t (abs_le.mpr ht)
    have h := (B.evolve x hx t (abs_le.mpr ht)).log hpos.ne'
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at h
  have hbound : ∀ t ∈ I, ‖deriv f t‖ ≤ divBound D w L := by
    intro t ht
    rw [(hd t ht).deriv,Real.norm_eq_abs]
    apply B.divergence hw hD hL
    rw [B.face_level hw hR hx (abs_le.mpr ht),add_sub_cancel_left]
    exact (abs_le.mpr ht).trans ((min_le_left _ _).trans (by linarith))
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (width_pos hw).le)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hbound (abs_le.mp hs) h₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,zero_sub,abs_neg] at hh
  have hd' : 0 ≤ divBound D w L := by unfold divBound; positivity
  have hb : f 0 - f s ≤ divBound D w L * width w :=
    (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hs hd'))
  have hb' := Real.exp_le_exp.mpr hb
  unfold f at hb'
  have hpos := B.positive x hx s hs
  rw [Real.exp_sub,Real.exp_log (B.positive x hx 0 (abs_le.mpr h₀)),
    Real.exp_log hpos,B.initial x hx] at hb'
  have hq := (gradient hw hD (x := x) (C := C)
    (by rw [C.boundary hR hx,sub_self,abs_zero]; positivity)).1
  have hg := one_div_le_one_div_of_le hq (B.grad x hx)
  unfold volumeDensity
  rw [← div_div,div_le_iff₀ (by positivity),mul_comm]
  exact hg.trans ((div_le_iff₀ hpos).mp hb')


theorem tube_area (P : Side C.core) :
    areaFactor D w L * (B.T P).measure ≤ μ.real (B.tube P) / R^3 := by
  have : IsFiniteMeasure ((B.T P).product w) := by unfold Face.product; infer_instance
  have he : ∀ᵐ z ∂(B.T P).product w, z.1 ∈ Icc (-width w) (width w) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hi := integral_mono_ae (integrable_const (volumeDensity D w L)) (B.integrable P)
    (he.mono fun z hz => B.density hw hD hL hR
      (P.frontier_subset (C.closed hR) ((B.T P).mem z.2)) (abs_le.mpr hz))
  rw [integral_const,smul_eq_mul,(B.T P).product_size hw] at hi
  rw [B.change]
  exact le_trans (le_of_eq (by unfold areaFactor; ring)) hi

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

/-- The constant is independent of the number of boundary components. -/
theorem total_area (S : Finset (Side C.core)) :
    areaFactor D w L * (∑ P ∈ S, (B.T P).measure) ≤ μ.real (ball o (2 * R)) / R^3 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun P _ => B.tube_area hw hD hL hR P)).trans ?_
  have hd : (S : Set (Side C.core)).PairwiseDisjoint B.toFlow.tube :=
    fun P _ Q _ h => B.tube_disjoint hw hR P Q h
  rw [← Finset.sum_div,← measureReal_biUnion_finset hd
    (fun P _ => (B.tube_compact hR P).measurableSet)
    (fun P _ => (B.tube_compact hR P).measure_lt_top.ne)]
  exact div_le_div_of_nonneg_right (measureReal_mono (iUnion₂_subset
    (fun P _ => B.tube_outer hw hR P)) measure_ball_lt_top.ne) (by positivity)

theorem torus_of_small (h : μ.real (ball o (2 * R)) / R^3 <
    areaFactor D w L * (4 * π / secBound D w L)) (P : Side C.core) :
    (B.T P).IsTorus := by
  have hi := (B.total_area hw hD hL hR {P}).trans_lt h
  rw [Finset.sum_singleton] at hi
  have h₁ := lt_of_mul_lt_mul_left hi (areaFactor_pos hw hL D).le
  have h₂ := (lt_div_iff₀ (secBound_pos hL D w)).mp h₁
  exact (B.T P).torus (B.curvature hw hD hL hR P) (by rwa [mul_comm])


end Collars
end Cut

end StationaryEnds.RiemannianAppendix
