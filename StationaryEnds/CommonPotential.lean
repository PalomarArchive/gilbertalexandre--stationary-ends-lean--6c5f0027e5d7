module

public import StationaryEnds.CommonMetric

/-!
# Cubic estimates for the potential equation

The coefficient and Christoffel symbols vanish quadratically in the data.
The Cartesian Laplacian defect and the full source vanish cubically.
The same power count controls the Lipschitz constants after taking one
factor off each order.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix
open scoped Matrix.Norms.Operator

namespace Scale

variable (S : Scale)

def Γ (a : Inner S.V) (k i j : I) : S.W :=
  (1/2:ℝ) • ∑ l, S.down (S.gi a k l) * (S.d i (S.shift a j l) +
    S.d j (S.shift a i l) - S.d l (S.shift a i j))

def lap (f : S.U) : S.W := ∑ i, S.d i (S.D i f)

def lapG (a : Inner S.V) (f : S.U) : S.W :=
  ∑ i, ∑ j, S.down (S.gi a i j) *
    (S.d i (S.D j f) - ∑ k, S.Γ a k i j * S.down (S.D k f))

def defect (a : Inner S.V) (f : S.U) : S.W :=
  ∑ i, ∑ j, (S.down ((1 - S.gi a) i j) * S.d i (S.D j f) +
    S.down (S.gi a i j) * ∑ k, S.Γ a k i j * S.down (S.D k f))

def tau (u : Pair S.U) (a : Inner S.V) : S.V :=
  (2:ℝ) • (S.PiU u + S.s * (S.gi a * S.H u).trace)

def coeff (u : Pair S.U) (a : Inner S.V) : S.W :=
  S.down ((2:ℝ) • S.tau u a - (1/2:ℝ) • S.sigma a)

def source (a : Pair S.U → Inner S.V) (u : Pair S.U) : Pair S.W :=
  (S.coeff u (a u) * S.down (S.up u.1) + S.defect (a u) u.1,
   S.coeff u (a u) * S.down (S.up u.2) + S.defect (a u) u.2)

lemma defect_eq (a : Inner S.V) (f : S.U) : S.defect a f = S.lap f - S.lapG a f := by
  have he : S.lap f = ∑ i, ∑ j, S.down ((1:Mat S.V) i j) * S.d i (S.D j f) := by
    simp only [lap,Matrix.one_apply,apply_ite S.down,map_one,map_zero,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [defect,he,lapG,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,map_sub]
  ring

lemma source_eq (a : Pair S.U → Inner S.V) (u : Pair S.U) :
    S.source a u =
      (S.coeff u (a u) * S.down (S.up u.1) + (S.lap u.1 - S.lapG (a u) u.1),
       S.coeff u (a u) * S.down (S.up u.2) + (S.lap u.2 - S.lapG (a u) u.2)) := by
  rw [source,defect_eq,defect_eq]

lemma source_iff (a : Pair S.U → Inner S.V) (u : Pair S.U) :
    (S.lap u.1,S.lap u.2) = S.source a u ↔
      S.lapG (a u) u.1 = S.coeff u (a u) * S.down (S.up u.1) ∧
      S.lapG (a u) u.2 = S.coeff u (a u) * S.down (S.up u.2) := by
  rw [source_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    constructor
    · linear_combination (norm := abel) h
    linear_combination (norm := abel) k
  rintro ⟨h,k⟩
  rw [h,k]
  constructor <;> abel

variable {a : Pair S.U → Inner S.V} {u : Pair S.U → S.U}

lemma coeff_bound (ha : Bound 2 a) : Bound 2 (fun y => S.coeff y (a y)) := by
  have hu : Bound 1 (fun y : Pair S.U => y) := Bound.one analyticAt_id rfl
  have hi := S.gi_bound ha (by decide)
  have ht := ((S.Pi_bound hu).add
    ((Bound.const S.s).mul (hi.mul (S.H_bound hu)).trace)).scale 2
  exact ((ht.scale 2).sub ((S.sigma_bound ha).scale (1/2))).clm S.down.toContinuousLinearMap

lemma Γ_bound (ha : Bound 2 a) (k i j : I) :
    Bound 2 (fun y => S.Γ (a y) k i j) := by
  have hi := S.gi_bound ha (by decide)
  have hs := S.shift_bound ha
  refine Bound.scale (1/2) (Bound.sum Finset.univ fun l => ?_)
  exact ((hi.entry k l).clm S.down.toContinuousLinearMap).mul
    ((((hs.entry j l).clm (S.d i)).add ((hs.entry i l).clm (S.d j))).sub
      ((hs.entry i j).clm (S.d l)))

lemma defect_bound (ha : Bound 2 a) (hu : Bound 1 u) :
    Bound 3 (fun y => S.defect (a y) (u y)) := by
  have hi := S.gi_bound ha (by decide)
  have hn := S.shift_bound ha
  have hh := hn.inv_sub (hn.at_zero (by decide))
  have hd (i : I) := hu.clm (S.D i)
  refine Bound.sum Finset.univ fun i => Bound.sum Finset.univ fun j => ?_
  have ht : Bound 3 (fun y => ∑ k, S.Γ (a y) k i j * S.down (S.D k (u y))) :=
    Bound.sum Finset.univ fun k =>
      (S.Γ_bound ha k i j).mul ((hd k).clm S.down.toContinuousLinearMap)
  exact (((hh.entry i j).clm S.down.toContinuousLinearMap).mul ((hd j).clm (S.d i))).add
    (((hi.entry i j).clm S.down.toContinuousLinearMap).mul ht)

lemma cubic (ha : Bound 2 a) : Bound 3 (S.source a) := by
  have hu : Bound 1 (fun y : Pair S.U => y) := Bound.one analyticAt_id rfl
  have hc := S.coeff_bound ha
  have hm (f : Pair S.U → S.U) (hf : Bound 1 f) :=
    hf.clm S.up.toContinuousLinearMap |>.clm S.down.toContinuousLinearMap
  exact (((hc.mul (hm _ hu.fst)).add (S.defect_bound ha hu.fst))).pair
    ((hc.mul (hm _ hu.snd)).add (S.defect_bound ha hu.snd))

/-- Simultaneous analytic dependence and growth for the output
`(W,g-I,Σ/s)` and the Einstein–Ernst source. -/
theorem controlled (hJ : S.Radial S.J) (hL : S.Radial S.L) :
    ∃ a : Pair S.U → Inner S.V, Bound 2 a ∧
      (∀ᶠ u in 𝓝 0, S.phi (u,a u) = a u ∧ a u ∈ S.constraint) ∧
      Bound 2 (fun u => (S.Wf (a u),S.g (a u)-1,S.sigma (a u))) ∧
      Bound 3 (S.source a) := by
  obtain ⟨a,ha,he⟩ := S.solve hJ hL
  refine ⟨a,ha,he,?_,S.cubic ha⟩
  have hg : Bound 2 (fun u => S.g (a u)-1) := by
    simpa only [g,add_sub_cancel_left] using S.shift_bound ha
  exact (S.W_bound ha).pair (hg.pair (S.sigma_bound ha))

end Scale

end StationaryEnds.Common
