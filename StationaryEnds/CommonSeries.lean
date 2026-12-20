module

public import StationaryEnds.CommonEuler

/-!
# Radial averages on formal or convergent power series

Directional Taylor series separate homogeneous coefficients. Their
Euler and averaging rules imply the scale laws without invoking any
choice of common domain of convergence.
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

abbrev Power := PowerSeries ℝ

structure Series (S : Scale) where
  ev : (I → ℝ) → S.W →ₐ[ℝ] Power
  sep : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  inj : Function.Injective S.down
  coord : ∀ x i, ev x (S.down (S.x i)) = PowerSeries.C (x i) * PowerSeries.X
  euler : ∀ x f n, PowerSeries.coeff n (ev x (S.E f)) =
    n * PowerSeries.coeff n (ev x (S.down f))
  one : ∀ x f n, PowerSeries.coeff n (ev x (S.down (S.J f))) =
    (n + 1 : ℝ)⁻¹ * PowerSeries.coeff n (ev x (S.down f))
  two : ∀ x f n, PowerSeries.coeff n (ev x (S.down (S.L f))) =
    (n + 2 : ℝ)⁻¹ * PowerSeries.coeff n (ev x (S.down f))

namespace Series

variable {S : Scale} (M : S.Series)

def jet (x : I → ℝ) := (M.ev x).comp S.down.toAlgHom

lemma coord' (x : I → ℝ) (i : I) :
    M.jet x (S.x i) = PowerSeries.C (x i) * PowerSeries.X :=
  M.coord x i

lemma diff (x : I → ℝ) (f : S.V) :
    M.ev x (S.E f) = PowerSeries.X * PowerSeries.derivative (M.jet x f) := by
  ext n
  rw [M.euler]
  change ↑n * PowerSeries.coeff n (M.jet x f) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ,mul_comm]

include M

lemma radial {R : S.V →L[ℝ] S.V} {k : ℝ}
    (h : ∀ x f n, PowerSeries.coeff n (M.jet x (R f)) =
      (n + k : ℝ)⁻¹ * PowerSeries.coeff n (M.jet x f)) : S.Radial R := by
  intro f hf
  apply M.inj
  apply M.sep
  intro x
  change M.jet x _ = M.jet x 0
  ext n
  simp only [map_sum,map_mul,M.coord',map_zero,← mul_assoc]
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,h]
    simp only [mul_assoc,← Finset.mul_sum]
    have he := congrArg (fun z => PowerSeries.coeff (n+1) (M.jet x z)) hf
    simp only [map_sum,map_mul,M.coord',map_zero,← mul_assoc,
      PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C] at he
    rw [he,mul_zero]

lemma product (f g : S.V) : S.E (f*g) = S.E f * S.down g + S.down f * S.E g := by
  apply M.sep
  intro x
  rw [map_add,map_mul (M.ev x),map_mul (M.ev x),M.diff,M.diff,M.diff,map_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  change _ = _ * M.jet x g + M.jet x f * _
  ring

lemma coord_euler (i : I) : S.E (S.x i) = S.down (S.x i) := by
  apply M.sep
  intro x
  rw [M.diff,M.coord',M.coord,PowerSeries.derivative_C_mul_X,mul_comm]

lemma one_euler (f : S.V) : S.E (S.J f) + S.down (S.J f) = S.down f := by
  apply M.sep
  intro x
  ext n
  rw [map_add,map_add,M.euler,M.one]
  field_simp

lemma two_euler (f : S.V) : S.E (S.L f) + 2 * S.down (S.L f) = S.down f := by
  apply M.sep
  intro x
  ext n
  rw [two_mul,map_add,map_add,map_add,map_add,M.euler,M.two]
  field_simp
  ring

theorem laws : S.Laws :=
  ⟨M.radial (k := 1) M.one,M.radial (k := 2) M.two,M.coord_euler,
    M.product,M.one_euler,M.two_euler⟩

end Series
end Scale

end StationaryEnds.Common
