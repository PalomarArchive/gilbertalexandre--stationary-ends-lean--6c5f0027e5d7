module

public import StationaryEnds.Completion.KerrTrace

/-!
# Diagonal symbols after a conformal change of radial gauge

The connection correction separates into a weight proportional to the
tensor rank and an analytic multiple of the squared Euclidean radius.
The same split gives the radial contraction of the trace-free Ricci tensor.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open Hansen Full4D

def phasePoint (x : Point) : Phase := ((1,x),x)

def atDiagonal (F : Phase → ℝ) (x : Point) : ℝ := F (phasePoint x)

def verticalVec (x : Point) : Phase := ((0,0),x)

variable {x : Point} {F : Phase → ℝ} {g : Point → Eikonal.Mat} {κ φ : Point → ℝ}

theorem phasePoint_an : AnalyticAt ℝ phasePoint x := by
  unfold phasePoint
  exact ContDiffAt.analyticAt (by fun_prop)

theorem diagonal_euler (hF : AnalyticAt ℝ F (phasePoint x)) :
    eulerF (atDiagonal F) x = fderiv ℝ F (phasePoint x) ((0,x),x) := by
  let w : ℝ → Phase := fun t => ((1,t • x),t • x)
  have ht : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).smul_const x
  have hw : HasDerivAt w ((0,x),x) 1 := ((hasDerivAt_const (1:ℝ) (1:ℝ)).prodMk ht).prodMk ht
  have he : w 1 = phasePoint x := by simp [w,phasePoint]
  have hh : DifferentiableAt ℝ F (w 1) := he.symm ▸ hF.differentiableAt
  have h := hh.hasFDerivAt.comp_hasDerivAt 1 hw
  rw [he] at h
  exact Kerr.radial_eq (hF.comp phasePoint_an) h

theorem diagonal_split (hF : AnalyticAt ℝ F (phasePoint x)) (g k : Family) :
    eulerF (atDiagonal F) x = D g k F (phasePoint x) +
      fderiv ℝ F (phasePoint x) (verticalVec (x + chrV (g 1) (k 1) x x)) := by
  rw [diagonal_euler hF,D,← map_add]
  simp [phasePoint,spray,verticalVec,Prod.mk_add_mk]

theorem radial_hess (h : Good g κ φ (phasePoint x).1)
    (hΓ : chrV g (inverse g) x x = 0) :
    (∑ i, ∑ j, hessian κ g (inverse g) i j x * x i * x j) =
      eulerF (eulerF κ) x - eulerF κ x := by
  have hk := diagonal_split (F:=Hansen.a κ) (x:=x)
    (Good.a_an h) (fun _ => g) (fun _ => inverse g)
  rw [D_a h, hΓ, add_zero] at hk
  have he : atDiagonal (Hansen.a κ) = eulerF κ :=
    funext fun y => (eulerF_eq_fderiv _ y).symm
  have hh := symbol_euler (z:=phasePoint x) (Good.covector_reg h)
  rw [covector_symbol,Nat.cast_one,one_mul] at hh
  rw [he, show fderiv ℝ (Hansen.a κ) (phasePoint x) (verticalVec x) =
    eulerF κ x from hh.trans (eulerF_eq_fderiv _ _).symm] at hk
  exact eq_sub_of_add_eq hk.symm

theorem radial_conformal_ricci (h : Good g κ φ (phasePoint x).1)
    (hΓ : chrV g (inverse g) x x = 0) (hgx : gqM (g x) x = sqR x) :
    atDiagonal (rho g κ) x = (∑ i, ∑ j, ricci g (inverse g) i j x * x i * x j) -
      (eulerF (eulerF κ) x - eulerF κ x) +
      (eulerF κ x)^2 + sqR x * theta g κ 1 x := by
  have hc (i j : Fin 3) := Good.transformed h 1 i j
  simp only [phasePoint] at hc
  have he : (∑ i, ∑ j, pd j κ x * pd i κ x * x i * x j) =
      (eulerF κ x)^2 := by
    simp only [sq,eulerF,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hh : (∑ i, ∑ j, hessian κ g (inverse g) j i x *
      x i * x j) = eulerF (eulerF κ) x - eulerF κ x := by
    rw [← radial_hess h hΓ,Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hg : (∑ i, ∑ j, theta g κ 1 x * g x j i * x i * x j) =
      sqR x * theta g κ 1 x := by
    rw [← hgx,Finset.sum_comm,gqM]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [atDiagonal,phasePoint,rho,curvature,hc,one_pow,one_mul,sub_mul,add_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,he,hh,hg]

theorem radial_conformal_spray (h : Good g κ φ (phasePoint x).1)
    (hΓ : chrV g (inverse g) x x = 0) (hgx : gqM (g x) x = sqR x) :
    chrV (G g κ 1) (I g κ 1) x x =
      (2 * eulerF κ x) • x -
        sqR x • Hansen.r g κ (phasePoint x) := by
  have he := Good.connection (z:=phasePoint x) h 1
  change chrV _ _ x x = chrV g (inverse g) x x + _ at he
  rw [he,hΓ,zero_add,one_smul,correction,
    eulerF_eq_fderiv]
  simp only [phasePoint,Hansen.a,hgx]

variable {n : ℕ} {T : ℝ → TField n}

def radialError (g : Point → Eikonal.Mat) (κ : Point → ℝ) (F : Phase → ℝ) (x : Point) :=
  fderiv ℝ F (phasePoint x) (verticalVec (Hansen.r g κ (phasePoint x)))

theorem error_analytic (h : Good g κ φ (phasePoint x).1) (hf : AnalyticAt ℝ F (phasePoint x)) :
    AnalyticAt ℝ (radialError g κ F) x := by
  have hr := Good.r_an (z:=phasePoint x) h
  have hy : AnalyticAt ℝ verticalVec (Hansen.r g κ (phasePoint x)) :=
    ContDiffAt.analyticAt (by unfold verticalVec; fun_prop)
  exact ContDiffAt.analyticAt
    ((hf.fderiv.comp phasePoint_an).contDiffAt.clm_apply
      ((hy.comp hr).comp phasePoint_an).contDiffAt)

theorem radial_symbol_step (h : Good g κ φ (phasePoint x).1)
    (hΓ : chrV g (inverse g) x x = 0) (hgx : gqM (g x) x = sqR x)
    (hT : RegularT T (phasePoint x).1) :
    D (G g κ) (I g κ) (symbol T) (phasePoint x) =
      (eulerF (atDiagonal (symbol T)) x -
      (n * (1+2*eulerF κ x)) * atDiagonal (symbol T) x) +
        sqR x * radialError g κ (symbol T) x := by
  have hd := diagonal_split hT.symbol_an (G g κ) (I g κ)
  have he := symbol_euler (z:=phasePoint x) hT
  change fderiv ℝ (symbol T) (phasePoint x) (verticalVec x) =
    n * atDiagonal (symbol T) x at he
  have hv : verticalVec (x + chrV (G g κ 1) (I g κ 1) x x) =
      (1 + 2 * eulerF κ x) • verticalVec x -
      sqR x • verticalVec (Hansen.r g κ (phasePoint x)) := by
    rw [radial_conformal_spray h hΓ hgx]
    simp [verticalVec,add_smul,Prod.smul_mk,Prod.mk_sub_mk,add_sub_assoc]
  rw [hv,map_sub,map_smul,map_smul,he,smul_eq_mul,smul_eq_mul] at hd
  rw [hd,radialError]
  ring

theorem regular_diagonal (h : Good g κ φ (phasePoint x).1) :
    ∀ᶠ y in 𝓝 x, Good g κ φ (phasePoint y).1 :=
  phasePoint_an.continuousAt.fst.tendsto.eventually (Good.near h)

theorem tensor_diagonal (h : RegularT T (phasePoint x).1) :
    ∀ᶠ y in 𝓝 x, RegularT T (phasePoint y).1 :=
  eventually_all.mpr fun i =>
    phasePoint_an.continuousAt.fst.tendsto.eventually (AnalyticAt.eventually_analyticAt (h i))

end

end StationaryEnds.CanonicalJets
