module

public import StationaryEnds.Completion.NullLists

/-!
# The canonical spacetime and realization of the prescribed null data

Rescaling at the chosen origin leaves the physical lapse, twist, metric and
section unchanged. The resulting vacuum end has the prescribed two lists
of covariant derivatives in its canonical chart and the original moments.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open Marked Punctured

variable {P : Orbit} {m : ℝ}

theorem Centered.rescale_metric (h : Centered P m) :
    ∀ᶠ x in puncture, metric P m x = scaleFactor P m x ^ 2 • P.g x ∧
      Omega P m x = scaleFactor P m x * radS x ∧ 0 < scaleFactor P m x := by
  filter_upwards [h.potentials.near.filter_mono nhdsWithin_le_nhds] with x hx
  simp [metric,Hansen.G,Hansen.c,Omega,defining,logScale,logRatio,Real.exp_log hx,
    two_mul,Real.exp_add,sq,scaleFactor,hx,confMetric,Eikonal.scale]

theorem Centered.rescale_potential (h : Centered P m) (f : Point → ℝ) :
    ∀ᶠ x in puncture, √(Omega P m x) * rescaled (scaleFactor P m) f x =
      √(radS x) * f x := by
  filter_upwards [h.rescale_metric] with x hx
  rw [hx.2.1,Real.sqrt_mul hx.2.2.le,rescaled]
  have hp := (Real.sqrt_pos.mpr hx.2.2).ne'
  field_simp

variable {A : Representative}

def Centered.physical (h : Centered A.orbit m) : PhysicalEnd where
  V := (PhysicalEnd.ofCompact (compactRepresentative A)).V
  W := (PhysicalEnd.ofCompact (compactRepresentative A)).W
  γ := (PhysicalEnd.ofCompact (compactRepresentative A)).γ
  α := compactShift A
  Ω := Omega A.orbit m
  h := metric A.orbit m
  M := massField A.orbit m
  J := spinField A.orbit m
  chart := ChartAt.ofChart h.chart
  mass := h.mass_an
  current := h.spin_an
  positive := (PhysicalEnd.ofCompact (compactRepresentative A)).positive
  metric_extension := by
    filter_upwards [h.rescale_metric,
      (PhysicalEnd.ofCompact (compactRepresentative A)).metric_extension] with x hx he
    change A.orbit.g x = radS x ^ 2 • _ at he
    rw [hx.1,hx.2.1,mul_pow,he,mul_smul]
  mass_extension := by
    filter_upwards [h.rescale_potential A.orbit.M,
      (PhysicalEnd.ofCompact (compactRepresentative A)).mass_extension] with x hx he
    exact hx.trans he
  current_extension := by
    filter_upwards [h.rescale_potential A.orbit.J,
      (PhysicalEnd.ofCompact (compactRepresentative A)).current_extension] with x hx he
    exact hx.trans he
  shift := (PhysicalEnd.ofCompact (compactRepresentative A)).shift
  twist := (PhysicalEnd.ofCompact (compactRepresentative A)).twist
  vacuum := (PhysicalEnd.ofCompact (compactRepresentative A)).vacuum

def Centered.framed (h : Centered A.orbit m) : FramedEnd :=
  ⟨h.physical,Frame.standard h.chart.base⟩

theorem Centered.moments (h : Centered A.orbit m) :
    h.framed.moments = A.moments := by
  have c := ChartAt.ofChart h.chart
  obtain ⟨_,hG,hM⟩ := c.frame_data h.mass_an
  obtain ⟨_,hH,hJ⟩ := c.frame_data h.spin_an
  simp only [FramedEnd.moments, framed,PhysicalEnd.moments,physical,
    Frame.standard,Matrix.transpose_one,Full4D.rot_one]
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · exact (Full4D.atZero_ghTensorSTF_eq hG h.chart.base hM n).trans
      (h.moment A.orbit.analytic_mass n)
  · exact (Full4D.atZero_ghTensorSTF_eq hH h.chart.base hJ n).trans
      (h.moment A.orbit.analytic_current n)

theorem Centered.metric_eq (h : Centered A.orbit m) :
    h.physical.metric = (compactRepresentative A).metric := rfl

theorem Centered.lists (h : Centered A.orbit m) :
    derivatives h.physical.h (scalarTensor h.physical.J) = spinList A.orbit m ∧
    derivatives h.physical.h (tfRicciField h.physical.h (inverse h.physical.h)) =
      ricciList A.orbit m := ⟨rfl,rfl⟩

theorem Centered.constraint (h : Centered A.orbit m) :
    ∀ᶠ x in 𝓝 (0:Point), h.physical.M x ^ 2 + h.physical.J x ^ 2 =
      m^2 + m^4 * h.physical.Ω x := by
  filter_upwards [h.potentials.constraint,h.potentials.near] with x he hx
  change _ = m^2 + m^4 * Omega A.orbit m x
  rw [Omega,defining,logScale,logRatio,Real.exp_log hx,radS_eq_sqR]
  exact he

theorem chi_identity {v w : ℝ} (hv : 0 < v) :
    √(1 + 4 * (((1 - v ^ 2 - w ^ 2)/(4*v))^2 + (w/(2*v))^2))/2 =
      (1 + v^2 + w^2)/(4*v) := by
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_eq_iff_eq_sq]
  · field_simp
    ring
  · positivity
  · positivity

theorem Centered.canonical (h : Centered A.orbit m) :
    ∀ᶠ x in puncture, h.physical.Ω x =
      ((1 + h.physical.V x^2 + h.physical.W x^2)/(4*h.physical.V x)-1/2)/m^2 := by
  let C := PhysicalEnd.ofCompact (compactRepresentative A)
  filter_upwards [h.omega_formula.filter_mono nhdsWithin_le_nhds,
    C.mass_extension,C.current_extension,C.positive,(radial_chart A.orbit).pos]
    with x he hM hJ hp hx
  change Omega A.orbit m x = ((1 + C.V x ^ 2 + C.W x ^ 2) / (4 * C.V x) - 1 / 2) / m ^ 2
  rw [he,← chi_identity hp,← hM,← hJ,mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ C.Ω x from hx.le)]
  unfold radicand lengthSq
  rw [← radS_eq_sqR]
  change _ = (√(1+4*(radS x * A.orbit.M x ^ 2 + radS x * A.orbit.J x ^ 2))/2-1/2)/m^2
  rw [← mul_add,← mul_assoc]

theorem physical_realization (hm : m ≠ 0) {ψ : ListOfRank 0} {Ψ : ListOfRank 2}
    (h : RegularLists ψ Ψ) :
    ∃ A : FramedEnd,
      A.axes.basis = 1 ∧ A.spacetime.M 0 = m ∧ A.spacetime.J 0 = 0 ∧ A.moments.1 1 = 0 ∧
      (∀ᶠ x in puncture, A.spacetime.Ω x =
        ((1 + A.spacetime.V x^2 + A.spacetime.W x^2)/(4*A.spacetime.V x)-1/2)/m^2) ∧
      (∀ᶠ x in 𝓝 (0:Point), A.spacetime.M x ^ 2 + A.spacetime.J x ^ 2 =
        m^2 + m^4 * A.spacetime.Ω x) ∧
      derivatives A.spacetime.h (scalarTensor A.spacetime.J) = ψ ∧
      derivatives A.spacetime.h (tfRicciField A.spacetime.h (inverse A.spacetime.h)) = Ψ := by
  obtain ⟨A,ha,rfl,rfl⟩ := (list_image hm ψ Ψ).mpr h
  refine ⟨ha.framed,rfl,?_,?_,?_,ha.canonical,ha.constraint,ha.lists⟩
  · change massField A.orbit m 0 = _
    rw [massField,rescaled,scaleFactor,ha.potentials.value,Real.sqrt_one,div_one,ha.mass]
  · change spinField A.orbit m 0 = _
    rw [spinField,rescaled,ha.current,zero_div]
  · rw [ha.moments]
    exact ha.center

end

end StationaryEnds.CanonicalJets
