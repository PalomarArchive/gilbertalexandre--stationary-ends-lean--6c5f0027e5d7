module

public import StationaryEnds.RiemannianAppendix.HorizontalJets

/-!
# Counting derivatives in products of Ernst components

The first index bounds the number of differentiations distributed among
the factors. The second bounds the number of factors from below. Their
sum is the exact scaling weight. The congruence rule only uses identities
on the orthonormal locus, where horizontal differentiation is tangent.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f h : Field} {z : State} {i j k : Index}

variable {v w : E3 → ℝ} {n m p r : ℕ}

/-- Homogeneous differential polynomials, allowing a lower bound on
multiplicity instead of specifying the exact number of factors. -/
inductive Poly (v w : E3 → ℝ) : ℕ → ℕ → Field → Prop where
  | zero (n p : ℕ) : Poly v w n p (fun _ => 0)
  | atom (n : ℕ) (q : Word n) (a : Entry) : Poly v w n 1 (jet C v w n q a)
  | add {n p : ℕ} {f h : Field} (hf : Poly v w n p f) (hh : Poly v w n p h) :
      Poly v w n p (fun z => f z + h z)
  | scale {n p : ℕ} {f : Field} (c : ℝ) (hf : Poly v w n p f) :
      Poly v w n p (fun z => c * f z)
  | mul {n m p r : ℕ} {f h : Field} (hf : Poly v w n p f) (hh : Poly v w m r h) :
      Poly v w (n+m) (p+r) (fun z => f z * h z)
  | relax {n p : ℕ} {f : Field} (hf : Poly v w n (p+1) f) :
      Poly v w (n+1) p f
  | congr {n p : ℕ} {f h : Field} (hf : Poly v w n p f)
      (hs : ∀ z, Orbit g v w z → ContDiffAt ℝ ∞ h z)
      (he : ∀ z, Orbit g v w z → regular g z → f z = h z) : Poly v w n p h

namespace Poly

variable {C}

theorem smooth (hf : Poly C v w n p f) (ho : Orbit g v w z) : ContDiffAt ℝ ∞ f z := by
  induction hf with
  | zero => exact contDiffAt_const
  | atom n q a => exact smooth_jet C ho n q a
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale _ _ h₁ => exact contDiffAt_const.mul h₁
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | relax _ h₁ => exact h₁
  | congr _ hs _ _ => exact hs _ ho

theorem neg (hf : Poly C v w n p f) : Poly C v w n p (fun z => -f z) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sub (hf : Poly C v w n p f) (hh : Poly C v w n p h) :
    Poly C v w n p (fun z => f z - h z) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

theorem div (hf : Poly C v w n p f) (c : ℝ) : Poly C v w n p (fun z => f z / c) := by
  simpa only [div_eq_mul_inv,mul_comm c⁻¹] using hf.scale c⁻¹

theorem pow_two (hf : Poly C v w n p f) : Poly C v w (n+n) (p+p) (fun z => (f z)^2) := by
  simpa only [sq] using hf.mul hf

theorem gate (hf : Poly C v w n p f) (P : Prop) [Decidable P] :
    Poly C v w n p (fun z => if P then f z else 0) := by
  by_cases h : P
  · simpa only [h,ite_true]
  · simp only [ite_eq_right h]
    exact zero _ _

theorem sum {ι : Type} [Fintype ι] {u : ι → Field} (hu : ∀ i, Poly C v w n p (u i)) :
    Poly C v w n p (fun z => ∑ i, u i z) := by
  classical
  suffices ∀ s : Finset ι, Poly C v w n p (fun z => ∑ i ∈ s, u i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

theorem derivative (hf : Poly C v w n p f) (i : Index) :
    Poly C v w (n+1) p (H C i f) := by
  induction hf with
  | zero n p =>
    have he : H C i (fun _ => (0:ℝ)) = (fun _ => 0) := funext (H_const C i 0)
    rw [he]
    exact zero _ _
  | atom n q a =>
    rw [← jet_cons C q i a]
    exact atom _ _ _
  | add hu hv h₁ h₂ =>
    exact (h₁.add h₂).congr
      (fun _ h => smooth_H C i ((hu.smooth h).add (hv.smooth h)))
      (fun _ h _ => (H_add C i (hu.smooth h) (hv.smooth h)).symm)
  | scale c hu h₁ =>
    apply (h₁.scale c).congr (fun _ h => smooth_H C i (contDiffAt_const.mul (hu.smooth h)))
    intro z h _
    rw [H_mul C i contDiffAt_const (hu.smooth h),H_const,zero_mul,zero_add]
  | @mul n m p r f h hf hh hu hv =>
    have hp := hu.mul hh
    rw [Nat.add_right_comm n 1 m] at hp
    exact (hp.add (hf.mul hv)).congr
      (fun _ ho => smooth_H C i ((hf.smooth ho).mul (hh.smooth ho)))
      (fun _ ho _ => (H_mul C i (hf.smooth ho) (hh.smooth ho)).symm)
  | relax _ ih => exact ih.relax
  | congr hu hs he h₁ =>
    apply h₁.congr (fun _ ho => smooth_H C i (hs _ ho))
    intro z ho hz
    exact H_congr C i (hu.smooth ho) (hs _ ho) hz
      (ho.near.mono fun y hy => he y hy)

theorem firstA (C : MetricConnection g) (v w : E3 → ℝ) (i : Index) :
    Poly C v w 0 1 (A v i) :=
  atom 0 Fin.elim0 (true,i)

theorem firstB (C : MetricConnection g) (v w : E3 → ℝ) (i : Index) :
    Poly C v w 0 1 (B v w i) :=
  atom 0 Fin.elim0 (false,i)

theorem ricci (C : MetricConnection g) (v w : E3 → ℝ) (i j : Index) :
    Poly C v w 0 2 (fun z => (A v i z * A v j z + B v w i z * B v w j z) / 2) :=
  (((firstA C v w i).mul (firstA C v w j)).add ((firstB C v w i).mul (firstB C v w j))).div 2
end Poly

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
