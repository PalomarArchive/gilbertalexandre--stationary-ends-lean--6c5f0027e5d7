module

public import StationaryEnds.RiemannianAppendix.NormalJacobi
public import StationaryEnds.RiemannianAppendix.RadialJacobian
public import StationaryEnds.RiemannianAppendix.PhysicalIntegration

/-!
# Contraction off the cut locus by two changes of variables

The initial vector is selected by minimizing distance. The ambiguity
on the cut locus is removed by a null measurable hull before taking
images. In particular, no negligible-cut hypothesis enters the volume
calculation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x : X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

namespace RadialMap

variable (G : RadialMap x)

def coord (Φ : E3 ≃ₜ X) := Φ.symm ∘ G.exp

def weight (Φ : E3 ≃ₜ X) (g : E3 → Bil3) (v : E3) :=
  |(fderiv ℝ (G.coord Φ) v).det| * Blowdown.density (g (G.coord Φ v))

def spherical (Φ : E3 ≃ₜ X) (g : E3 → Bil3) (r₀ : ℝ) (v : E3) (t : ℝ) :=
  radius t r₀ ‖v‖ ^ 2 * G.weight Φ g (shrink t r₀ v)

def log (y : X) := Classical.choose (G.minimizing y)

theorem exp_log (y : X) : G.exp (G.log y) = y :=
  (Classical.choose_spec (G.minimizing y)).1

theorem dist_log (y : X) : dist y x = ‖G.log y‖ :=
  (Classical.choose_spec (G.minimizing y)).2

theorem log_short (y : X) : G.log y ∈ G.short := by
  change dist (G.exp _) _ = _
  rw [G.exp_log,G.dist_log]

theorem log_inj : Function.Injective G.log :=
  Function.LeftInverse.injective G.exp_log

theorem coord_eq (Φ : E3 ≃ₜ X) : Φ ∘ G.coord Φ = G.exp := by
  funext v
  simp [coord]

theorem spherical_one (Φ : E3 ≃ₜ X) (g : E3 → Bil3) (r₀ : ℝ)
    {v : E3} (hv : v ≠ 0) : G.spherical Φ g r₀ v 1 = ‖v‖ ^ 2 * G.weight Φ g v := by
  simp [spherical,shrink,scale,radius,div_self (norm_ne_zero_iff.mpr hv)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ]

/-- A fixed exceptional set for all contractions and offsets at this center. -/
def bad (μ : Measure X) := toMeasurable μ (G.exp '' insert 0 G.last)

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem regular {y : X} (hy : y ∉ G.bad μ) :
    G.log y ∈ G.uncut ∧ y ≠ x := by
  constructor
  · by_contra hn
    exact hy (subset_toMeasurable μ _ ⟨G.log y, Or.inr ⟨G.log_short y,hn⟩,G.exp_log y⟩)
  · rintro rfl
    exact hy (subset_toMeasurable μ _ ⟨0,Or.inl rfl,G.center⟩)

theorem bad_null (h : Blowdown.Physical μ Φ g) (hd : Differentiable ℝ (G.coord Φ)) :
    μ (G.bad μ) = 0 := by
  rw [bad,measure_toMeasurable,← G.coord_eq Φ]
  refine h.null_exp ?_ hd.differentiableOn
  rw [insert_eq]
  exact measure_union_null (measure_singleton _) G.last_null

theorem integrate (h : Blowdown.Physical μ Φ g) (hd : Differentiable ℝ (G.coord Φ))
    {K : Set E3} (hm : MeasurableSet K) (hi : InjOn G.exp K) (w : X → ℝ≥0∞) :
    ∫⁻ y in G.exp '' K, w y ∂μ =
      ∫⁻ v in K, ENNReal.ofReal (G.weight Φ g v) * w (G.exp v) := by
  have hi' : InjOn (G.coord Φ) K := fun _ ha _ hb eq => hi ha hb (Φ.symm.injective eq)
  have he := h.lintegral_exp hm hi' w (fun v _ => hd v)
  rw [G.coord_eq Φ] at he
  simpa only [weight,coord,Function.comp_apply,Homeomorph.apply_symm_apply] using he

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem log_exp {v : E3} (hi : InjOn G.exp G.uncut) (hv : v ∈ G.uncut)
    (hbad : G.exp v ∉ G.bad μ) : G.log (G.exp v) = v :=
  hi (G.regular hbad).1 hv (G.exp_log _)

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem radius_gt {D : Set X} {r₀ : ℝ} (hD : ∀ y ∈ D, y ≠ x → r₀ < dist y x)
    {y : X} (hy : y ∈ D \ G.bad μ) : r₀ < ‖G.log y‖ :=
  (hD y hy.1 (G.regular hy.2).2).trans_eq (G.dist_log y)

omit [MeasurableSpace X] [BorelSpace X] in
theorem area_ratio {r₀ l : ℝ} (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1)
    {v : E3} (hv : r₀ < ‖v‖) (hJ : JacobiRay (G.spherical Φ g r₀ v)) :
    ENNReal.ofReal |(fderiv ℝ (shrink l r₀) v).det| *
      ENNReal.ofReal (G.weight Φ g (shrink l r₀ v)) =
    ENNReal.ofReal (G.weight Φ g v) *
      ENNReal.ofReal (l * G.spherical Φ g r₀ v l / G.spherical Φ g r₀ v 1) := by
  have hn := hr₀.trans_lt hv
  have hn' := norm_pos_iff.mp hn
  have he := G.spherical_one Φ g r₀ hn'
  obtain ⟨b,_,_,_,_,_,hb,hb'⟩ := hJ
  have hz := (hb' 1 ⟨zero_lt_one,hb⟩).1
  rw [he] at hz
  have hwp : 0 < G.weight Φ g v := pos_of_mul_pos_right hz (sq_nonneg _)
  rw [shrink_det _ _ hn',abs_of_pos (mul_pos (pow_pos (scale_mem hr₀ hl hv).1 2) hl.1),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hl.1.le),← ENNReal.ofReal_mul hwp.le,he]
  congr 1
  unfold scale spherical
  field_simp

/-- Polar contractions for a smooth exponential. Curvature enters only in
the Jacobi assertion. Both the exceptional set and the measure identity
are derived here. -/
theorem contract_aligned (h : Blowdown.Physical μ Φ g) (hd : Differentiable ℝ (G.coord Φ))
    (hi : InjOn G.exp G.uncut) {D : Set X} {r₀ l : ℝ}
    (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1) (hD : ∀ y ∈ D, y ≠ x → r₀ < dist y x)
    (hJ : ∀ v ∈ G.uncut, G.exp v ∈ D → r₀ < ‖v‖ → JacobiRay (G.spherical Φ g r₀ v)) :
    ∃ C : NormalContraction μ D x l r₀,
      ∀ y ∈ D \ C.cut, dist y (C.f y) = dist y x - dist (C.f y) x := by
  let f y := G.exp (shrink l r₀ (G.log y))
  let J y := G.spherical Φ g r₀ (G.log y)
  have hreg {y : X} (hy : y ∈ D \ G.bad μ) := G.radius_gt hD hy
  have hshort {y : X} (hy : y ∈ D \ G.bad μ) : shrink l r₀ (G.log y) ∈ G.uncut :=
    G.uncut_inward (G.log_short y) (scale_mem hr₀ hl (hreg hy))
  have hrad {y : X} (hy : y ∈ D \ G.bad μ) : JacobiRay (J y) :=
    hJ _ (G.regular hy.2).1 (by rw [G.exp_log]; exact hy.1) (hreg hy)
  refine ⟨⟨G.bad μ,measurableSet_toMeasurable _ _,G.bad_null h hd,
    f,?_,?_,J,fun _ hy => hrad hy,?_⟩,?_⟩
  · intro y hy z hz e
    exact G.log_inj (shrink_inj hr₀ hl (hreg hy) (hreg hz) (hi (hshort hy) (hshort hz) e))
  · intro y hy
    have hz : dist (f y) x = ‖shrink l r₀ (G.log y)‖ := G.uncut_short (hshort hy)
    rw [hz,norm_shrink hr₀ hl (hreg hy),G.dist_log]
    rfl
  case refine_4 =>
    intro y hy
    have hn := hr₀.trans_lt (hreg hy)
    have ht := (G.partial_eq (G.log_short y) (Ioo_subset_Icc_self
      (scale_mem hr₀ hl (hreg hy)))).2
    rw [G.exp_log] at ht
    have hz : dist (f y) x = ‖shrink l r₀ (G.log y)‖ := G.uncut_short (hshort hy)
    change dist y (f y) = dist y x - dist (f y) x
    rw [hz,norm_shrink hr₀ hl (hreg hy),G.dist_log]
    unfold f shrink
    rw [ht,sub_mul,one_mul,scale,div_mul_cancel₀ _ hn.ne']
  intro K hK hm
  let U := G.uncut ∩ G.exp ⁻¹' K
  have hum : MeasurableSet U := G.measurable_uncut.inter (hm.preimage G.cont.measurable)
  have hui : InjOn G.exp U := hi.mono inter_subset_left
  have hlog {v : E3} (hv : v ∈ U) : G.log (G.exp v) = v :=
    G.log_exp hi hv.1 (hK hv.2).2
  have hut : U ⊆ {v | r₀ < ‖v‖} := by
    intro v hv
    have ht := hreg (hK hv.2)
    rwa [hlog hv] at ht
  have hus : G.exp '' U = K := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv.2
    · intro hy
      exact ⟨G.log y,⟨(G.regular (hK hy).2).1,show G.exp (G.log y) ∈ K by
        rwa [G.exp_log]⟩,G.exp_log y⟩
  let V := shrink l r₀ '' U
  have hshr : InjOn (shrink l r₀) U := (shrink_inj hr₀ hl).mono hut
  have hd' (v : E3) (hv : v ∈ U) : DifferentiableAt ℝ (shrink l r₀) v :=
    shrink_diff l r₀ (norm_pos_iff.mp (hr₀.trans_lt (hut hv)))
  have hvm : MeasurableSet V := hum.image_of_continuousOn_injOn
    (fun v hv => (hd' v hv).continuousAt.continuousWithinAt) hshr
  have hvi : InjOn G.exp V := by
    apply hi.mono
    rintro _ ⟨v,hv,rfl⟩
    exact G.uncut_inward (G.uncut_short hv.1) (scale_mem hr₀ hl (hut hv))
  have hvs : f '' K = G.exp '' V := by
    rw [← hus, image_image, show V = shrink l r₀ '' U from rfl, image_image]
    exact image_congr fun v hv => by dsimp [f]; rw [hlog hv]
  rw [hvs]
  refine ⟨hvm.image_of_continuousOn_injOn G.cont.continuousOn hvi,?_⟩
  have hvol := G.integrate h hd hvm hvi (fun _ => 1)
  simp only [setLIntegral_one,mul_one] at hvol
  rw [hvol,← hus,G.integrate h hd hum hui]
  unfold V
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hum (f' := fderiv ℝ (shrink l r₀))
    (fun v hv => (hd' v hv).hasFDerivAt.hasFDerivWithinAt) hshr]
  refine setLIntegral_congr_fun hum ?_
  intro v hv
  dsimp only [J]
  rw [hlog hv]
  exact G.area_ratio hr₀ hl (hut hv) (hJ v hv.1 (hK hv.2).1 (hut hv))

theorem contract (h : Blowdown.Physical μ Φ g) (hd : Differentiable ℝ (G.coord Φ))
    (hi : InjOn G.exp G.uncut) {D : Set X} {r₀ l : ℝ}
    (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1) (hD : ∀ y ∈ D, y ≠ x → r₀ < dist y x)
    (hJ : ∀ v ∈ G.uncut, G.exp v ∈ D → r₀ < ‖v‖ → JacobiRay (G.spherical Φ g r₀ v)) :
    Nonempty (NormalContraction μ D x l r₀) := by
  obtain ⟨C,_⟩ := G.contract_aligned h hd hi hr₀ hl hD hJ
  exact ⟨C⟩

end RadialMap
end StationaryEnds.RiemannianAppendix
