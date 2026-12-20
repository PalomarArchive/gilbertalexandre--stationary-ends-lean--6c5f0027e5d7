module

public import StationaryEnds.Completion.KerrCoordinates
public import StationaryEnds.Completion.KerrRicci

/-!
# Cartesian presentation of the Kerr spacetime

The polar and azimuthal gradient terms recombine into the Euclidean form
and the square of the infinitesimal rotation. Both the twist equation and
Ricci flatness follow by pullback on this chart.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured SectionChange Marked

namespace Cartesian

variable {μ a : ℝ} {x : Point}

theorem decompose (x : Point) (i j : Fin 3) :
    cylinder x*x i*x j + inclination x i*inclination x j +
    sqR x*axisForm x i*axisForm x j = sqR x*cylinder x*(1:Eikonal.Mat) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [inclination,axisForm,cylinder,sqR,Fin.sum_univ_three] <;> ring

theorem Sector.orbit_pull (H : Sector μ a x) :
    pullMetric (mapBL μ a) (BL.orbit μ a) x = orbit μ a x := by
  ext i j
  rw [H.metric]
  simp only [pullMetric,BL.orbit,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
    Fin.sum_univ_three,H.jac0,H.jac1,H.jac2,H.disc,H.l,H.h]
  simp
  field_simp [H.r.ne',H.sq.ne',H.cyl.ne',H.b.ne']
  rw [rho_sq]
  have he : B μ a x ^ 2 = delta μ a x + a^2*cylinder x := by rw [delta]; ring
  rw [he]
  linear_combination delta μ a x * decompose x i j

theorem Sector.shift_pull (H : Sector μ a x) :
    pullForm (mapBL μ a) (BL.shift μ a) x = shift μ a x := by
  ext i
  simp [pullForm,mulVec,dotProduct,Fin.sum_univ_three,BL.shift,shift,H.jac2,H.h,H.l]
  simp [mapBL]
  field_simp [H.r.ne',H.sq.ne',H.cyl.ne',H.d.ne']

theorem Sector.near (H : Sector μ a x) : ∀ᶠ y in 𝓝 x, Sector μ a y := by
  filter_upwards [H.smooth_rho.continuousAt.eventually (lt_mem_nhds H.r),
    (analytic_B μ a x).continuousAt.eventually (lt_mem_nhds H.b),
    (analytic_delta μ a x).continuousAt.eventually (lt_mem_nhds H.d),
    H.smooth_sigma.continuousAt.eventually (lt_mem_nhds H.s),
    (analyticAt_coord 0 x).continuousAt.eventually_ne H.x0] with y hy hb hd hs hn
  exact ⟨⟨hy,hb,hd,hs⟩,hn⟩

theorem Sector.transport (H : Sector μ a x) (hg : MetricC3 (orbit μ a) (inverse (orbit μ a)) x) :
    Transport (fields μ a) (BL.fields μ a) (mapBL μ a) 1 x := by
  refine ⟨H.smooth,H.orbit_pull,mul_eq_one_comm.mp hg.inv.self_of_nhds,
    H.domain.metric.metricNear,H.V,H.near.mono fun _ h => h.W,
    H.domain.smooth_w.differentiableAt (by simp),?_⟩
  rw [H.determinant,one_mul,abs_of_pos (div_pos H.b (pow_pos H.sq _))]

theorem Sector.primitive (H : Sector μ a x) (hg : MetricC3 (orbit μ a) (inverse (orbit μ a)) x) :
    (fields μ a).Primitive 1 (shift μ a) x := by
  have h := (H.transport hg).primitive H.domain.primitive
  rw [one_mul] at h
  exact h.congr (H.near.mono fun _ h => h.shift_pull)

theorem Sector.pull {z : Event} (H : Sector μ a (spat z)) :
    pullMetric (rise (mapBL μ a)) ((BL.fields μ a).metric (BL.shift μ a)) z =
      (fields μ a).metric (shift μ a) z :=
  rise_metric (H.smooth.differentiableAt (by simp)) H.orbit_pull H.V H.domain.v.ne'
    H.shift_pull.symm

/-- On every azimuthal chart the compact Cartesian line element is
the time-preserving pullback of the rotating vacuum metric. -/
theorem Sector.boyerLindquist {z : Event} (H : Sector μ a (spat z)) :
    (fields μ a).metric (shift μ a) z = (jacMat (rise (mapBL μ a)) z)ᵀ *
      BL.boyerLindquist μ a (mapBL μ a (spat z)) * jacMat (rise (mapBL μ a)) z := by
  rw [← H.pull,pullMetric]
  have hd : BL.Domain μ a (spat (rise (mapBL μ a) z)) := by rw [spat_rise]; exact H.domain
  rw [hd.line_element,spat_rise]

theorem Sector.vacuum {z : Event} (H : Sector μ a (spat z))
    (hg : MetricC3 ((fields μ a).metric (shift μ a)) (fun y => ((fields μ a).metric (shift μ a) y)⁻¹) z)
    (i j : Fin 4) :
    ricci ((fields μ a).metric (shift μ a)) (fun y => ((fields μ a).metric (shift μ a) y)⁻¹) i j z = 0 := by
  have hd : BL.Domain μ a (spat (rise (mapBL μ a) z)) := by rw [spat_rise]; exact H.domain
  refine vacuum_pullback hg (Fields.metricC3 (A:=BL.fields μ a) (α:=BL.shift μ a)
    hd.metric hd.smooth_shift (hd.smooth_v.of_le (by simp)) hd.v)
    (rise_smooth (H.smooth.of_le (by simp))) ?_ hd.vacuum i j
  filter_upwards [spatL.continuous.continuousAt.eventually H.near] with p hp
  exact Sector.pull hp

end Cartesian

end

end StationaryEnds.Kerr
