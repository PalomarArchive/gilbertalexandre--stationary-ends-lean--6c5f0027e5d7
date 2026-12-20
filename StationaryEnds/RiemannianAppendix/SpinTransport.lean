module

public import StationaryEnds.RiemannianAppendix.SpinProjection

/-!
# Transport on a cylinder

Transport a frame by repeated orthogonal projection without changing
its sign in the double covering. The terminal angular period is thus
constrained when the terminal axis is antipodal.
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

variable {n : Plane → E3} {a b : ℝ} {k : ℤ}

lemma periodic_reduce {F : Type*} {f : Plane → F} (h : Function.Periodic f (1,0))
    (s t : ℝ) : f (Int.fract s,t) = f (s,t) := by
  have he := h.sub_zsmul_eq (x := (s,t)) ⌊s⌋
  have ht : (s,t) - ⌊s⌋ • ((1:ℝ),(0:ℝ)) = (Int.fract s,t) := by
    ext <;> simp
  rw [ht] at he
  exact he

lemma row_uniform (hn : Continuous n) (hp : Function.Periodic n (1,0)) (a b : ℝ) :
    ∃ δ > (0:ℝ), ∀ s u v, u ∈ Icc a b → v ∈ Icc a b → |u-v| < δ →
      dist (n (s,u)) (n (s,v)) < 1 := by
  have h := (isCompact_Icc (a := ((0:ℝ),a)) (b := (1,b))).uniformContinuousOn_of_continuous
    hn.continuousOn
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp h 1 one_pos
  refine ⟨δ,hδ,?_⟩
  intro s u v hu hv hh
  have he (t) (ht : t ∈ Icc a b) : (Int.fract s,t) ∈ Icc ((0:ℝ),a) (1,b) :=
    ⟨⟨Int.fract_nonneg _,ht.1⟩,⟨(Int.fract_lt_one _).le,ht.2⟩⟩

  rw [← periodic_reduce hp s u,← periodic_reduce hp s v]
  exact hc _ (he u hu) _ (he v hv) (by simpa [Prod.dist_eq,Real.dist_eq,hδ] using hh)

def Transport (n : Plane → E3) (k : ℤ) (a b : ℝ) :=
  ∀ A : Edge n a k, ∃ B : Edge n b k,
    swept n a b = period (row n b) B.m - period (row n a) A.m

lemma Transport.comp {c : ℝ} (hab : Transport n k a b) (hbc : Transport n k b c)
    (hn : ContDiff ℝ 1 n) : Transport n k a c := by
  intro A
  obtain ⟨B,hB⟩ := hab A
  obtain ⟨C,hC⟩ := hbc B
  exact ⟨C,by rw [← swept_add hn a b c,hB,hC]; ring⟩

theorem transport (hab : a ≤ b) (hn : ContDiff ℝ 2 n)
    (hu : ∀ z, ‖n z‖ = 1) (hp : Function.Periodic n (1,0)) : Transport n k a b := by
  obtain ⟨δ,hδ,he⟩ := row_uniform hn.continuous hp a b
  have go (r : ℕ) : ∀ x y : ℝ, a ≤ x → y ≤ b → x ≤ y → y-x < (2:ℝ)^r * δ →
      Transport n k x y := by
    induction r with
    | zero =>
      intro x y hx hy hxy hd A
      rw [pow_zero,one_mul] at hd
      apply A.extend hxy hn hu hp
      intro s t ht
      rw [mem_Icc] at ht
      exact he s t x ⟨hx.trans ht.1,ht.2.trans hy⟩ ⟨hx,hxy.trans hy⟩
        (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith)
    | succ r ih =>
      intro x y hx hy hxy hd
      rw [pow_succ] at hd
      exact (ih x ((x+y)/2) hx (by linarith) (by linarith) (by linarith)).comp
        (ih _ y (by linarith) hy (by linarith) (by linarith)) (hn.of_le (by simp))
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
  exact go r a b le_rfl le_rfl hab ((div_lt_iff₀ hδ).mp hr)

theorem swept_antipodal (A : Edge n a k) (hab : a ≤ b)
    (hn : ContDiff ℝ 2 n) (hu : ∀ z, ‖n z‖ = 1) (hp : Function.Periodic n (1,0))
    (hf : ∀ s, n (s+1/2,b) = -n (s,b)) :
    ∃ l : ℤ, swept n a b + period (row n a) A.m = -2 * π * l ∧
      (-1:ℝ)^l = -(-1:ℝ)^k := by
  obtain ⟨B,hB⟩ := transport hab hn hu hp A
  have hc : ContDiff ℝ 2 (row n b) := smooth_row (fun _ => hn.contDiffAt)
  obtain ⟨l,hl,hp⟩ := B.mono.period (hc.of_le (by simp)) (B.smooth.of_le (by simp)) hf
  exact ⟨l,by rw [hB,sub_add_cancel,hl],hp⟩

end Spin

end StationaryEnds.RiemannianAppendix.Cut
