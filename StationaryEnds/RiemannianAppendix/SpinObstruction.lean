module

public import StationaryEnds.RiemannianAppendix.SpinPhase

/-!
# An odd framed boundary forces angular area

The two capping families remove the boundary of the suspended map.
Its integral degree leaves a multiple of four π. Odd spin pairing
then forces at least two π of uncorrected angular flux.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Degree hiding triple det3
open FacePatch

variable {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}
    {R : Ramp} {f : E3 → ℝ} {D : Stokes.Form E3} {n : E3 → E3}
    {F : ι → Plane → ℝ} {a b : ι → ℤ} {ν Z : ι → Plane → E3}

def Ramp.rim (R : Ramp) (f : Plane → ℝ) (n ν Z : Plane → E3) :=
  R.cap f ν (common n ν) - R.cap f n (common n ν) - R.cap f ν Z

private lemma collect_terms (s k : ι → ℤ) (a b c : ι → ℝ) :
    (∑ i, (s i:ℝ) * (π/2 * (a i - b i) + -(π/2) * (c i + 2*π * (k i:ℝ)))) =
      π/2 * ((∑ i, (s i:ℝ) * (a i - b i - c i)) -
        2*π * ((∑ i, s i * k i : ℤ) : ℝ)) := by
  push_cast
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma Ramp.north_curve (R : Ramp) : Differentiable ℝ (fun t => R.code t north) :=
  fun _ => (R.code_smooth (n := fun _ => north) (f := id) contDiffAt_id
    (fun _ => contDiffAt_const)).differentiableAt (by norm_num)

theorem BoundaryStokes.phase_degree (h : BoundaryStokes S Y sign)
    (hS : IsCompact S) (hs : volume (frontier S) = 0)
    (hy : ∀ i z, Y i z ∈ S) (hY : ∀ i, Differentiable ℝ (Y i))
    (hf : SmoothPhase S f D) (hn : Axis S R f n)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (he : ∀ i z, (F i z : Circle) = (f (Y i z) : Circle))
    (hm : ∀ i, Meeting R (F i) (n ∘ Y i) (ν i))
    (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (L : ∀ i, Signs (ν i) (Z i)) :
    ∃ l : ℤ, (∫ x in S, R.bulk f n x) +
      ∑ i, (sign i:ℝ) * R.rim (F i) (n ∘ Y i) (ν i) (Z i) =
        2*π * ((2*l + ∑ i, sign i * (a i*(L i).r-b i*(L i).p) : ℤ) : ℝ) := by
  choose U hU h₀ h₁ hu using fun i => (hm i).cylinder (hF i)
  choose V hV h₂ h₃ hv using fun i =>
    (L i).cylinder R (hF i) (hm i).aux (hZ i)
  obtain ⟨l,hl⟩ := h.relative_degree hS hs hy hY (hn.section_smooth hf)
    (hn.section_unit hf) hU hV
    (fun i z => (h₀ i z).trans (R.code_of_circle (he i z) _))
    (fun i z => (h₁ i z).trans (h₂ i z).symm) h₃ R.north_curve
    (fun i => (hF i).smooth.differentiable (by norm_num))
  simp_rw [hu,hv] at hl
  rw [R.integral_bulk,collect_terms sign (fun i => a i*(L i).r-b i*(L i).p)] at hl
  refine ⟨l,?_⟩
  unfold Ramp.rim
  apply mul_left_cancel₀ (ne_of_gt pi_pos)
  push_cast at hl ⊢
  linarith

lemma odd_flux {r : ℝ} {m : ℤ} (hm : ¬ Even m)
    (h : ∃ l : ℤ, r = 2*π*((2*l + m : ℤ) : ℝ)) : 2*π ≤ |r| := by
  obtain ⟨l,rfl⟩ := h
  have he : 2*l + m ≠ 0 := by
    intro he
    exact hm ⟨-l,by omega⟩
  have hu : 1 ≤ |((2*l+m:ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs he
  rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
  exact le_mul_of_one_le_right (by positivity) hu

theorem BoundaryStokes.angular_bound (h : BoundaryStokes S Y sign)
    (hS : IsCompact S) (hs : volume (frontier S) = 0)
    (hy : ∀ i z, Y i z ∈ S) (hY : ∀ i, Differentiable ℝ (Y i))
    (hf : SmoothPhase S f D) (hn : Axis S R f n)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (he : ∀ i z, (F i z : Circle) = (f (Y i z) : Circle))
    (hm : ∀ i, Meeting R (F i) (n ∘ Y i) (ν i))
    (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (L : ∀ i, Signs (ν i) (Z i))
    (hodd : ¬ Even (∑ i, sign i * (a i*(L i).r - b i*(L i).p))) :
    2*π ≤ |(∫ x in S, R.bulk f n x) +
      ∑ i, (sign i:ℝ) * R.rim (F i) (n ∘ Y i) (ν i) (Z i)| :=
  odd_flux hodd (h.phase_degree hS hs hy hY hf hn hF he hm hZ L)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
