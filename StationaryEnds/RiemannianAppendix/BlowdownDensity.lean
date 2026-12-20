module

public import StationaryEnds.RiemannianAppendix.BlowdownTravel
public import StationaryEnds.RiemannianAppendix.BlowdownJacobi
public import StationaryEnds.RiemannianAppendix.ExteriorVariations

/-!
# Quadratic radial volume from measured convergence

The limit uses only a local comparison of distances and the density
of the rescaled volume in polar boxes. Neither a convergence hypothesis
on the original Jacobi fields nor an injectivity radius for those normal
rays is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [MetricSpace Y]
  {o : X} {U : ℕ → ℝ × Y → X} {S : ℕ → ℝ} {t s r₀ v : ℝ} {y : Y}

/-- The coefficient of the polar box of width `d` is its transverse disk
area `π d²` times radial thickness `2 t d` times the angular area ratio. -/
def polarDensity (D : RadialJacobi) (t : ℝ) := 2 * π * (t * D.J t / D.J 1)

theorem Germ.density_relation {a : ℝ × Y} (G : Germ o S U a)
    (hS : Tendsto S atTop atTop) (hal : AlignedNormals μ o r₀)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (ht : 0 < t) (hs : 0 < s) (hst : s < t)
    (hg : G.Good t y) (hg' : G.Good s y)
    {A B : ℝ} (ha : Growth μ S (box U t y) A) (hb : Growth μ S (box U s y) B) :
    B = (s/t)^3 * A := by
  have hl : 0 < s/t := div_pos hs ht
  have hl' := (div_lt_one ht).mpr hst
  obtain ⟨C,hC⟩ := hal _ ⟨hl,hl'⟩
  have hA := (G.measured_boxes ht hg).and (G.in_window hS r₀ ht hg (lt_add_one t))
  have hr : s < (s/t)*(t+1) := by
    rw [mul_add,div_mul_cancel₀ _ ht.ne',mul_one]
    exact lt_add_of_pos_right _ hl
  have hB := G.in_window hS r₀ hs hg' hr
  simp only [mul_assoc] at hB
  refine mass_transport hS hvol hl hl'.le (by positivity : 0 < t + 1) C ha hb hA hB ?_ ?_
  · filter_upwards [G.capture hS r₀ ht hs hg hg',hA] with p hp hA'
    intro x hx
    have hx' : x ∈ (closedBall o r₀)ᶜ \ C.cut := ⟨(hA'.2 hx.1).2,hx.2⟩
    exact hp x hx.1 _ (Match.normal C rfl hs ht hx' (hC x hx'))
  · filter_upwards [G.capture hS r₀ hs ht hg' hg] with p hp
    intro x hx hx'
    exact hp _ hx' x (Match.normal C rfl hs ht hx (hC x hx)).symm

theorem Germ.normalized_density {a : ℝ × Y} (G : Germ o S U a)
    (hS : Tendsto S atTop atTop) (hal : AlignedNormals μ o r₀)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (ht : 0 < t) (hs : 0 < s)
    (hg : G.Good t y) (hg' : G.Good s y)
    {f : ℝ → ℝ} (ha : Growth μ S (box U t y) (f t))
    (hb : Growth μ S (box U s y) (f s)) :
    f s / s^3 = f t / t^3 := by
  rcases lt_trichotomy s t with h | rfl | h
  · rw [G.density_relation hS hal hvol ht hs h hg hg' ha hb]
    field_simp
  · rfl
  · rw [G.density_relation hS hal hvol hs ht h hg' hg hb ha]
    field_simp

/-- The radial area coefficient on an arbitrary limit ray is quadratic.
The proof never uses the vanishing of a cut locus on the limit link. -/
theorem quadratic_of_measured (hS : Tendsto S atTop atTop)
    (hal : AlignedNormals μ o r₀)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    {D : RadialJacobi}
    (hg : ∀ t ∈ band, Nonempty (Germ o S U (t,y)))
    (hm : ∀ t ∈ band, Growth μ S (box U t y) (polarDensity D t)) :
    D.Quadratic := by
  let f (u : ℝ) := polarDensity D u / u^3
  have hd (t : ℝ) (ht : t ∈ band) : HasDerivAt f 0 t := by
    obtain ⟨G⟩ := hg t ht
    apply (hasDerivAt_const t (f t)).congr_of_eventuallyEq
    filter_upwards [G.good_near t y,band_open.mem_nhds ht] with s hs hs'
    exact G.normalized_density hS hal hvol (band_pos ht) (band_pos hs')
      (G.good_self t y) hs (hm _ ht) (hm _ hs')
  intro t ht
  have hu := band_pos ht
  have hJ := D.positive 1 band_one
  have he := RadialJacobi.ray_const hd ht
  unfold f polarDensity at he
  field_simp at he
  nlinarith

end StationaryEnds.RiemannianAppendix.Blowdown
