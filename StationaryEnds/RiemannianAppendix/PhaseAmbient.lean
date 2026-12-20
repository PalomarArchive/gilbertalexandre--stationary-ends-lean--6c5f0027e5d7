module

public import StationaryEnds.RiemannianAppendix.PhasePatch
public import StationaryEnds.RiemannianAppendix.AmbientPartition

/-!
# Physical derivative estimates for the integral cocycle phase

The ambient extension has on each closed piece exactly the first two
jets of the corresponding weighted sum of the original partition.
Consequently both physical estimates are uniform in the cocycle.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.PhasePatch

variable {n m : ℕ} {C₀ : Cochain n} {x : E3} {ψ : Fin n → E3 → ℝ}
variable {R B : ℝ} {g : E3 → Bil3} {C : MetricConnection g}

def combination (ψ : Fin n → E3 → ℝ) (c : Cochain n) (i : Fin n) (x : E3) : ℝ :=
  ∑ j, (c i j : ℝ) • ψ j x

theorem smooth_combination (hs : ∀ i, ContDiffAt ℝ ∞ (ψ i) x) (i : Fin n) :
    ContDiffAt ℝ ∞ (combination ψ C₀ i) x :=
  ContDiffAt.sum fun j _ => (contDiffAt_const (c := (C₀ i j : ℝ))).smul (hs j)

theorem d_combination (hs : ∀ i, DifferentiableAt ℝ (ψ i) x) (i : Fin n) :
    fderiv ℝ (combination ψ C₀ i) x =
      ∑ j, (C₀ i j : ℝ) • fderiv ℝ (ψ j) x := by
  unfold combination
  rw [fderiv_fun_sum (A := fun j y => (C₀ i j : ℝ) • ψ j y)
    (fun j _ => (hs j).const_smul (C₀ i j : ℝ))]
  exact Finset.sum_congr rfl fun j _ => fderiv_fun_const_smul (hs j) _


theorem dd_combination (hs : ∀ i, ContDiffAt ℝ ∞ (ψ i) x) (i : Fin n) :
    fderiv ℝ (fderiv ℝ (combination ψ C₀ i)) x =
      ∑ j, (C₀ i j : ℝ) • fderiv ℝ (fderiv ℝ (ψ j)) x := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (ψ i) y :=
    eventually_all.mpr fun j =>
      (((hs j).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ hy =>
        hy.differentiableAt (by simp)
  have he : fderiv ℝ (combination ψ C₀ i) =ᶠ[𝓝 x] fun y =>
      ∑ j, (C₀ i j : ℝ) • fderiv ℝ (ψ j) y := hh.mono fun _ hy => d_combination hy i
  have hd (j) := ((hs j).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_fun_sum (A := fun j y => (C₀ i j : ℝ) • fderiv ℝ (ψ j) y)
    (fun j _ => (hd j).const_smul (C₀ i j : ℝ))]
  exact Finset.sum_congr rfl fun j _ => fderiv_fun_const_smul (hd j) _

theorem weighted_bound (hn : n ≤ m) (hc : ∀ i j, (C₀ i j).natAbs ≤ coefficientBound m)
    (hR : 0 ≤ R) (hB : 0 ≤ B) {a : Fin n → ℝ} (ha : ∀ i, R * |a i| ≤ B)
    (i : Fin n) :
    R * |∑ j, (C₀ i j:ℝ) * a j| ≤ liftBudget m B := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hR).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j : Fin n, (coefficientBound m : ℝ) * B := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul (NetPartition.bound_cast hc i j) (ha j)
        (mul_nonneg hR (abs_nonneg _)) (by positivity)
    _ = (n:ℝ) * (coefficientBound m * B) := by simp [nsmul_eq_mul]
    _ ≤ _ := by unfold liftBudget; gcongr


theorem combination_bound (hn : n ≤ m) (hc : ∀ i j, (C₀ i j).natAbs ≤ coefficientBound m)
    (hR : 0 < R) (hB : 0 < B) (hs : ∀ i, ContDiffAt ℝ ∞ (ψ i) x)
    (i : Fin n) (u v : E3)
    (ha : ∀ i, R * |fderiv ℝ (ψ i) x u| ≤ B ∧ R^2 * |C.hessian (ψ i) x u v| ≤ B) :
    R * |fderiv ℝ (combination ψ C₀ i) x u| ≤ liftBudget m B ∧
      R^2 * |fderiv ℝ (fderiv ℝ (combination ψ C₀ i)) x u v -
        fderiv ℝ (combination ψ C₀ i) x (C.Γ x u v)| ≤ liftBudget m B := by
  rw [dd_combination hs,d_combination (fun j => (hs j).differentiableAt (by simp))]
  simp only [sum_apply,smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,← mul_sub]
  refine ⟨weighted_bound hn hc hR.le hB.le (fun j => (ha j).1) i,?_⟩
  exact weighted_bound hn hc (sq_nonneg R) hB.le
    (a := fun j => fderiv ℝ (fderiv ℝ (ψ j)) x u v - fderiv ℝ (ψ j) x (C.Γ x u v))
    (fun j => by rw [← C.hessian_eq (hs j)]; exact (ha j).2) i

end Cut.PhasePatch


namespace Cut.NetPartition

open PhasePatch

variable {X : Type*} {Y : Type} [MetricSpace X] [MetricSpace Y] {n m : ℕ} {δ R B : ℝ}
variable {Φ : E3 ≃ₜ X} {S : Set X} {e : Y → X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {U : NetPartition Y n δ} {c : Cochain n}

theorem Ambient.phase (h : U.Ambient C Φ e S R B)
    (he : range e = S) (hr : S ⊆ closure (interior S)) (hR : 0 < R) (hB : 0 < B)
    (hn : n ≤ m) (hc : Cocycle U.graph c) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound m) :
    ∃ f D, Spin.SmoothPhase (Φ ⁻¹' S) f D ∧
      (∀ p, (f (Φ.symm (e p)) : Circle) = U.map hc p) ∧
      ∀ x ∈ Φ ⁻¹' S, ∀ u v, g x u u = 1 → g x v v = 1 →
        R * |D x u| ≤ liftBudget m B ∧
        R^2 * |fderiv ℝ D x u v - D x (C.Γ x u v)| ≤ liftBudget m B := by
  obtain ⟨ψ,hψ⟩ := h
  have hs (i) (x) (hx : x ∈ Φ ⁻¹' S) := ((hψ i).2 _ hx).1
  have hp (p) : Φ.symm (e p) ∈ Φ ⁻¹' S := by
    rw [mem_preimage,Φ.apply_symm_apply,← he]
    exact mem_range_self _
  have hi {x} (hx : x ∈ Φ ⁻¹' S) : ∃ p, Φ.symm (e p) = x := by
    obtain ⟨p,he'⟩ := he.symm.subset hx
    exact ⟨p,congrArg Φ.symm he' |>.trans (Φ.symm_apply_apply x)⟩
  have hl (p : Y) (i : Fin n) :
      combination ψ c i (Φ.symm (e p)) = U.localValue c i p := by
    unfold combination localValue
    exact Finset.sum_congr rfl fun j _ => by rw [(hψ j).1,smul_eq_mul,mul_comm]
  let A : Patches (Φ ⁻¹' S) c :=
    { ψ := ψ
      a := combination ψ c
      smooth := hs
      regular := fun _ _ hx => smooth_combination (fun j => hs j _ hx) _
      total := by
        intro x hx
        obtain ⟨p,rfl⟩ := hi hx
        exact (Finset.sum_congr rfl fun j _ => ((hψ j).1 p).symm).trans (U.total _)
      overlap := by
        intro x hx i j hai haj
        obtain ⟨p,rfl⟩ := hi hx
        rw [hl,hl]
        rw [← (hψ i).1] at hai
        rw [← (hψ j).1] at haj
        exact U.overlap hc hai haj }
  have hg (p : Y) : 0 < A.ψ (U.near p) (Φ.symm (e p)) :=
    (U.positive_near p).trans_eq ((hψ _).1 p)
  refine ⟨A.phase,A.differential,A.smooth_phase,?_,?_⟩
  · intro p
    exact (A.agrees (hp p) (hg p)).self_of_nhds.1.trans
      (congrArg (fun a : ℝ => (a:Circle)) ((A.value (hp p) (hg p)).trans (hl p _)))
  intro x hx u v hu hv
  obtain ⟨p,rfl⟩ := hi hx
  have hr' : Φ ⁻¹' S ⊆ closure (interior (Φ ⁻¹' S)) := by
    rw [← Φ.preimage_interior,← Φ.preimage_closure]
    exact preimage_mono hr
  obtain ⟨h₁,h₂⟩ := A.jets hr' hx (hg p)
  rw [h₁,h₂]
  exact combination_bound hn hb hR hB (fun j => hs j _ hx) _ u v
    (fun j => ((hψ j).2 _ hx).2 _ _ hu hv)

end Cut.NetPartition

end StationaryEnds.RiemannianAppendix
