module

public import StationaryEnds.Completion.KerrTwist

/-!
# Kerr in the Boyer–Lindquist chart

The diagonal orbit connection gives the three-dimensional Ricci and lapse
equations by differentiation. The vacuum lift verifies the Ricci tensor
of the displayed four-dimensional line element.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

namespace BL

variable {μ a : ℝ} {x : Point}

def coeff (μ a : ℝ) (x : Point) (k i j : Fin 3) : ℝ :=
  let u := (x 0-μ)/h μ a x
  let v := a^2*x 1/h μ a x
  let p := (x 0-μ)/d μ a x
  let t := x 1/l x
  ![!![u-p, v, 0; v,-u*d μ a x/l x,0; 0,0,-u*d μ a x*l x],
    !![-v*l x/d μ a x,u,0; u,v+t,0; 0,0,x 1*l x*d μ a x/h μ a x],
    !![0,0,p; 0,0,-t; p,-t,0]] k i j

theorem Domain.pd_orbit (H : Domain μ a x) (i j k : Fin 3) :
    pd i (fun z => orbit μ a z j k) x =
      (Matrix.diagonal ![
        (pd i (h μ a) x*d μ a x-h μ a x*pd i (d μ a) x)/d μ a x^2,
        (pd i (h μ a) x*l x-h μ a x*pd i l x)/l x^2,
        pd i (d μ a) x*l x+d μ a x*pd i l x]) j k := by
  by_cases hjk : j = k
  · subst k
    simp only [orbit,diagonal_apply_eq]
    have hd := (smooth_d μ a x).differentiableAt (by simp)
    have hl := (smooth_l x).differentiableAt (by simp)
    have hh := (smooth_h μ a x).differentiableAt (by simp)
    fin_cases j
    · exact pd_quot hh hd H.hd.ne' i
    · exact pd_quot hh hl H.hl.ne' i
    · exact pd_mul hd hl i
  · simp [orbit,diagonal_apply_ne _ hjk,pd_const_fun]

set_option maxHeartbeats 1400000 in
theorem Domain.christoffel (H : Domain μ a x) (k i j : Fin 3) :
    StationaryEnds.christoffel (orbit μ a) (dual μ a) k i j x = coeff μ a x k i j := by
  simp only [StationaryEnds.christoffel,chrAt,dMat,Matrix.of_apply,H.pd_orbit,pd_h,pd_l,pd_d]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [coeff,dual,Matrix.diagonal_apply] <;>
    field_simp [H.hd.ne',H.hl.ne',H.hh.ne']

theorem Domain.pd_christoffel (H : Domain μ a x) (k i j b : Fin 3) :
    pd b (StationaryEnds.christoffel (orbit μ a) (dual μ a) k i j) x =
      pd b (fun z => coeff μ a z k i j) x :=
  pd_congr (H.near.mono fun _ e => e.christoffel k i j) b

@[fun_prop] theorem diff_h (μ a : ℝ) (x : Point) : DifferentiableAt ℝ (h μ a) x :=
  (smooth_h μ a x).differentiableAt (by simp)

@[fun_prop] theorem diff_d (μ a : ℝ) (x : Point) : DifferentiableAt ℝ (d μ a) x :=
  (smooth_d μ a x).differentiableAt (by simp)

@[fun_prop] theorem diff_l (x : Point) : DifferentiableAt ℝ l x :=
  (smooth_l x).differentiableAt (by simp)

set_option maxHeartbeats 3000000 in
theorem Domain.curvature (H : Domain μ a x) (i j : Fin 3) :
    ricci (orbit μ a) (dual μ a) i j x = source μ a x i j := by
  simp only [ricci,riemann,H.pd_christoffel,H.christoffel,Fin.sum_univ_three]
  have hd := H.hd.ne'
  have hl := H.hl.ne'
  have hh := H.hh.ne'
  fin_cases i <;> fin_cases j <;> simp [source,coeff]
  all_goals
    simp (disch:= first | assumption | fun_prop (disch:=assumption)) only
      [pd_add,pd_sub,pd_mul,pd_neg,pd_quot,pd_const_fun,pd_coord,pd_h,pd_d,pd_l]
  all_goals simp
  all_goals field_simp
  all_goals first | ring1 | unfold h d l; ring

set_option maxHeartbeats 1000000 in
theorem Domain.laplacian (H : Domain μ a x) :
    covLap (orbit μ a) (dual μ a) (lapse μ a) x = (lapse μ a x)⁻¹ *
      (invQuad (dual μ a x) (grad (lapse μ a) x) (grad (lapse μ a) x) -
       invQuad (dual μ a x) (grad (BL.twist μ a) x) (grad (BL.twist μ a) x)) := by
  have hc (k i j) : chrAt (dual μ a x) (fun z => dMat (orbit μ a) z x) k i j =
      coeff μ a x k i j := H.christoffel k i j
  simp only [covLap,covLapAt,covHessAt,invQuad,grad,hc,smul_eq_mul,Fin.sum_univ_three]
  simp [dual,H.dd_v,H.pd_v,H.pd_w,coeff]
  unfold lapse
  field_simp [H.hh.ne',H.hd.ne',H.hl.ne',H.hq.ne']
  unfold h d l q
  ring

theorem Domain.vacuum {p : Fin 4 → ℝ} (H : Domain μ a (spat p)) (i j : Fin 4) :
    ricci ((fields μ a).metric (shift μ a)) (fun z => ((fields μ a).metric (shift μ a) z)⁻¹) i j p = 0 := by
  have hv := H.smooth_v.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
  have ha (k) := (contDiffAt_pi.mp H.smooth_shift k).of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
  have hm := metricC3_stat4 hv H.v.ne' ha H.metric
  have hi : (fun z => (stat4 (lapse μ a) (shift μ a) (orbit μ a) z)⁻¹) =ᶠ[𝓝 p]
      stat4Inv (lapse μ a) (shift μ a) (dual μ a) :=
    hm.inv.mono fun _ hy => Matrix.inv_eq_right_inv hy
  change ricci (stat4 (lapse μ a) (shift μ a) (orbit μ a))
    (fun z => (stat4 (lapse μ a) (shift μ a) (orbit μ a) z)⁻¹) i j p = 0
  rw [ricci_congr (EventuallyEq.refl _ _) hi]
  exact ricci4D_stationaryMetric_eq_zero hv ha H.metric (H.smooth_w.of_le (by simp))
    H.v H.positive (fun b c => (H.curvature b c).trans (H.stress b c)) H.laplacian
    (H.near.mono fun _ h => h.twist) i j

/-- The Kerr line element, with `c = cos θ` in place of the polar angle. -/
def boyerLindquist (μ a : ℝ) (x : Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1+2*μ*x 0/q a x,0,0,-2*μ*a*x 0*l x/q a x;
    0,q a x/d μ a x,0,0;
    0,0,q a x/l x,0;
    -2*μ*a*x 0*l x/q a x,0,0,l x*(x 0^2 + a^2 + 2*μ*a^2*x 0*l x/q a x)]

theorem Domain.line_element {p : Fin 4 → ℝ} (H : Domain μ a (spat p)) :
    (fields μ a).metric (shift μ a) p = boyerLindquist μ a (spat p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Punctured.Fields.metric,stat4,fields,lapse,orbit,shift,stationaryMetric4D,boyerLindquist]
  all_goals field_simp [H.hh.ne',H.hq.ne',H.hd.ne',H.hl.ne']
  all_goals unfold h q
  all_goals try unfold d l
  all_goals ring

end BL

end

end StationaryEnds.Kerr
