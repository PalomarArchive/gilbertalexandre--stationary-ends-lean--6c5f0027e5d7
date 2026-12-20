module

public import StationaryEnds.RiemannianAppendix.LocalBoundaryFlux
public import StationaryEnds.RiemannianAppendix.SpinLink
public import StationaryEnds.RiemannianAppendix.SurfaceAlgebra

/-!
# The full Stokes formula for smoothly parametrized torus boundaries

Split an alternating two-form into the three Cartesian components.
The elementary flux formulas reassemble to its exterior derivative
and the oriented pullbacks through the actual central slices.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Stokes

def coord (i : Fin 3) : Covector := EuclideanSpace.proj i

theorem axes_ev (i : Fin 3) : axes i = Surface.ev i := by
  simp [axes,Surface.ev]

theorem coord_ev (i j : Fin 3) : coord i (Surface.ev j) = if j = i then 1 else 0 := by
  change (Surface.ev j) i = _
  simp [Surface.ev,eq_comm]

theorem coordinate (a : Covector) (i : Fin 3) :
    trilinear a (coord (i+1)) (coord (i+2)) = a (Surface.ev i) := by
  fin_cases i <;> simp [trilinear,triple,skew,axes_ev,coord_ev]


theorem alternating {W : E3 → E3 → ℝ}
    (h : ∃ L : Bil3, ∀ u v, W u v = L u v ∧ W u v = -W v u) (u v : E3) :
    W (Surface.ev 1) (Surface.ev 2) * skew (coord 1) (coord 2) u v +
    W (Surface.ev 2) (Surface.ev 0) * skew (coord 2) (coord 0) u v +
    W (Surface.ev 0) (Surface.ev 1) * skew (coord 0) (coord 1) u v = W u v := by
  obtain ⟨L,hL⟩ := h
  have he := Surface.rotor_eq L u v
  have hl (x y : E3) : L x y = W x y := (hL x y).1.symm
  simp [Surface.dot,Fin.sum_univ_succ,Surface.cross,Surface.rotor,hl] at he
  rw [(hL v u).2,(hL (Surface.ev 2) (Surface.ev 1)).2,
    (hL (Surface.ev 0) (Surface.ev 2)).2,(hL (Surface.ev 1) (Surface.ev 0)).2] at he
  have hv (i : Fin 3) (x : E3) : coord i x = x i := rfl
  simp only [skew,hv]
  linarith


namespace Region

variable {n : ℕ} (R : Region n)

theorem local_coordinate {f : E3 → ℝ} (i : Fin 3) (hf : ∀ x ∈ R.K, ContDiffAt ℝ 1 f x) :
    IntegrableOn (fun x => fderiv ℝ f x (Surface.ev i)) R.K ∧
    (∀ j, IntegrableOn ((R.T j).density f (coord (i+1)) (coord (i+2)) 0) square) ∧
    (∫ x in R.K, fderiv ℝ f x (Surface.ev i)) =
      ∑ j, ∫ z in square, (R.T j).density f (coord (i+1)) (coord (i+2)) 0 z := by
  simpa only [coordinate] using R.local_flux (coord (i+1)) (coord (i+2)) hf

theorem boundaryStokes :
    Spin.BoundaryStokes R.K (fun i => (R.T i).slice 0) (fun _ => 1) := by
  intro W hW hL
  have h (i j k : Fin 3) :=
    R.local_coordinate (f := fun x => W x (Surface.ev j) (Surface.ev k)) i
      (fun x hx => hW x hx _ _)
  obtain ⟨hi,hb,he⟩ := h 0 1 2
  obtain ⟨hi',hb',he'⟩ := h 1 2 0
  obtain ⟨hi'',hb'',he''⟩ := h 2 0 1
  erw [integral_add (hi.add hi') hi'']
  simp only [Pi.add_apply]
  rw [integral_add hi hi',he,he',he'',
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [← integral_add (hb i) (hb' i),
    ← integral_add ((hb i).add (hb' i)) (hb'' i),Int.cast_one,one_mul]
  refine setIntegral_congr_fun (show MeasurableSet square from measurableSet_Icc) fun z _ => ?_
  exact alternating (hL _ (R.slice_mem i z)) _ _

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
