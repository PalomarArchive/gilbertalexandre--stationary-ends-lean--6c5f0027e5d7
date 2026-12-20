module

public import StationaryEnds.Completion.KerrCartesian

/-!
# The transformation to Boyer–Lindquist coordinates

The compact Cartesian coordinate derivative has positive determinant on
the azimuthal chart where the first coordinate does not vanish.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured SectionChange Marked

namespace Cartesian

def mapBL (μ a : ℝ) (x : Point) : Point :=
  ![p μ a x/ρ x,x 2/ρ x,Real.arctan (x 1/x 0)]

structure Sector (μ a : ℝ) (x : Point) : Prop extends Region μ a x where
  x0 : x 0 ≠ 0

variable {μ a : ℝ} {x : Point}

theorem Sector.cyl (H : Sector μ a x) : 0 < cylinder x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero H.x0) (sq_nonneg _)

theorem Sector.l (H : Sector μ a x) : BL.l (mapBL μ a x) = cylinder x / sqR x := by
  simp [BL.l,mapBL,div_pow,rho_sq,cylinder_eq]
  field_simp [H.sq.ne']

theorem Sector.q (H : Sector μ a x) : BL.q a (mapBL μ a x) = sigma μ a x/sqR x := by
  simp [BL.q,mapBL,div_pow,rho_sq,sigma]
  field_simp [H.sq.ne']

theorem Sector.h (H : Sector μ a x) : BL.h μ a (mapBL μ a x) = delta μ a x/sqR x := by
  calc
    _ = BL.q a (mapBL μ a x)-2*μ*(mapBL μ a x) 0 := by unfold BL.h BL.q; ring
    _ = _ := by
      rw [H.q,sigma_eq]
      simp only [mapBL,Matrix.cons_val_zero]
      rw [← rho_sq]
      field_simp [H.r.ne']
      ring

theorem Sector.disc (H : Sector μ a x) : BL.d μ a (mapBL μ a x) = B μ a x ^ 2/sqR x := by
  calc
    _ = BL.h μ a (mapBL μ a x) + a^2 * BL.l (mapBL μ a x) := by unfold BL.h BL.d BL.l; ring
    _ = _ := by rw [H.h,H.l,delta]; ring

theorem Sector.domain (H : Sector μ a x) : BL.Domain μ a (mapBL μ a x) := by
  constructor
  · rw [H.disc]
    exact div_pos (pow_pos H.b _) H.sq
  · rw [H.l]
    exact div_pos H.cyl H.sq
  · rw [H.h]
    exact div_pos H.d H.sq
  · rw [H.q]
    exact div_pos H.s H.sq

theorem Sector.V (H : Sector μ a x) : v μ a x = BL.lapse μ a (mapBL μ a x) := by
  rw [BL.lapse,H.q,H.h,v]
  field_simp [H.sq.ne']

theorem Sector.W (H : Sector μ a x) : w μ a x = BL.twist μ a (mapBL μ a x) := by
  rw [BL.twist,H.q,w]
  simp only [mapBL,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [← rho_sq]
  field_simp [H.r.ne']

theorem Sector.smooth (H : Sector μ a x) : ContDiffAt ℝ ∞ (mapBL μ a) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact H.smooth_p.div H.smooth_rho H.r.ne'
  · exact (analyticAt_coord 2 x).contDiffAt.div H.smooth_rho H.r.ne'
  · exact Real.contDiff_arctan.contDiffAt.comp _
      ((analyticAt_coord 1 x).contDiffAt.div (analyticAt_coord 0 x).contDiffAt H.x0)

theorem Region.pd_rho (H : Region μ a x) (i : Fin 3) :
    pd i ρ x = x i / ρ x := by
  have he := pd_sq (H.smooth_rho.differentiableAt (by simp)) i
  rw [show (fun y => ρ y ^ 2) = sqR from funext rho_sq, pd_sqR] at he
  field_simp [H.r.ne']
  linarith

theorem Region.pd_p (H : Region μ a x) (i : Fin 3) :
    pd i (p μ a) x = 2*kappa μ a*x i + μ*x i/ρ x := by
  unfold p
  have hs := (analyticAt_sqR x).differentiableAt
  have hr := H.smooth_rho.differentiableAt (by simp)
  rw [pd_add (g:=fun z => μ * ρ z) _ ((differentiableAt_const _).mul hr),
    pd_mul (differentiableAt_const μ) hr,H.pd_rho,pd_const_fun,
    pd_add (differentiableAt_const _) (g:=fun y => kappa μ a*sqR y)
      ((differentiableAt_const _).mul hs),pd_mul (differentiableAt_const _) hs,
    pd_const_fun,pd_const_fun,pd_sqR]
  · ring
  · exact (differentiableAt_const _).add ((differentiableAt_const _).mul hs)

def inclination (x : Point) (i : Fin 3) := (if i = 2 then sqR x else 0) - x 2 * x i

theorem Sector.jac0 (H : Sector μ a x) (i : Fin 3) :
    jacMat (mapBL μ a) x 0 i = -(B μ a x * x i)/(sqR x * ρ x) := by
  change pd i (fun z => p μ a z/ρ z) x = _
  rw [BL.pd_quot (H.smooth_p.differentiableAt (by simp))
    (H.smooth_rho.differentiableAt (by simp)) H.r.ne',H.pd_p,H.pd_rho,p,B,← rho_sq]
  field_simp [H.r.ne']
  ring

theorem Sector.jac1 (H : Sector μ a x) (i : Fin 3) :
    jacMat (mapBL μ a) x 1 i = inclination x i/(sqR x * ρ x) := by
  change pd i (fun z => z 2/ρ z) x = _
  rw [BL.pd_quot (analyticAt_coord 2 x).differentiableAt
    (H.smooth_rho.differentiableAt (by simp)) H.r.ne',H.pd_rho,pd_coord,inclination,← rho_sq]
  by_cases hi : i = 2 <;> simp [hi,eq_comm] <;> field_simp [H.r.ne']

theorem Sector.jac2 (H : Sector μ a x) (i : Fin 3) :
    jacMat (mapBL μ a) x 2 i = axisForm x i/cylinder x := by
  let f : Profile := fun z => z 1/z 0
  have hf : DifferentiableAt ℝ f x :=
    by unfold f; fun_prop (disch:=exact H.x0)
  have h := (Real.hasDerivAt_arctan (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change pd i (Real.arctan ∘ f) x = _
  rw [pd,h.fderiv]
  change 1/(1+f x ^ 2) * pd i f x = _
  unfold f
  rw [BL.pd_quot (analyticAt_coord 1 x).differentiableAt
    (analyticAt_coord 0 x).differentiableAt H.x0,pd_coord,pd_coord]
  have hx := H.x0
  have hc : 0 < x 0 ^ 2 + x 1 ^ 2 := H.cyl
  fin_cases i <;> simp [axisForm,cylinder] <;> field_simp

theorem Sector.determinant (H : Sector μ a x) : (jacMat (mapBL μ a) x).det = B μ a x/sqR x ^ 2 := by
  simp [Matrix.det_fin_three,H.jac0,H.jac1,H.jac2,axisForm,inclination]
  field_simp [H.r.ne',H.sq.ne',H.cyl.ne']
  rw [rho_sq]
  unfold cylinder sqR
  simp only [Fin.sum_univ_three]
  ring

end Cartesian

end

end StationaryEnds.Kerr
