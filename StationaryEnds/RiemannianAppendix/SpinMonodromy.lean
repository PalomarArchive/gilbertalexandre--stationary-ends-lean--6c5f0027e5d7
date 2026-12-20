module

public import StationaryEnds.RiemannianAppendix.SpinStrip

/-!
# Spin monodromy under a homotopy of frames

Lifts on a strip carry the same deck transformation at both ends.
The statement requires only continuity, including continuity at the
edges and no extension outside the closed strip.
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

def Monodromy (n m : ℝ → E3) (k : ℤ) :=
  ∃ Q : ℝ → ℍ, Continuous Q ∧ (∀ t, Lift (n t) (m t) (Q t)) ∧
    ∀ t, Q (t+1) = (-1:ℝ)^k • Q t

variable {n m : ℝ → E3} {k : ℤ}

lemma Monodromy.sign (h : Monodromy n m k) {Q : ℝ → ℍ} (hQ : Continuous Q)
    (hl : ∀ t, Lift (n t) (m t) (Q t)) (t : ℝ) : Q (t+1) = (-1:ℝ)^k • Q t := by
  obtain ⟨U,hU,hu,hh⟩ := h
  obtain ⟨l,he⟩ := lift_sign hU hQ hu hl
  rw [he,hh,he,smul_comm]

lemma Monodromy.period (h : Monodromy n m k) (hn : ContDiff ℝ 1 n) (hm : ContDiff ℝ 1 m)
    (he : ∀ t, n (t+1/2) = -n t) :
    ∃ l : ℤ, Spin.period n m = -2 * π * l ∧ (-1:ℝ)^l = -(-1:ℝ)^k := by
  obtain ⟨_,hQ,hl,hp⟩ := h
  exact antipodal_period hn hm he hQ hl hp

lemma Monodromy.compare (h : Monodromy n m k) {l : ℤ} (h' : Monodromy n m l) :
    (-1:ℝ)^k = (-1:ℝ)^l := by
  obtain ⟨Q,hQ,hl,hp⟩ := h'
  exact smul_left_injective ℝ (hl 0).nonzero
    ((h.sign hQ hl 0).symm.trans (hp 0))

lemma Monodromy.exists (hn : Continuous n) (hm : Continuous m) (h : ∀ s, Pair (n s) (m s))
    (hnp : Function.Periodic n 1) (hmp : Function.Periodic m 1) :
    ∃ k, Monodromy n m k := by
  obtain ⟨Q,hQ,hl⟩ := lift_pair hn hm h
  obtain ⟨k,hk⟩ := lift_sign hQ (Q' := fun s => Q (s+1)) (by fun_prop) hl
    (fun t => by simpa only [hnp t,hmp t] using hl (t+1))
  exact ⟨k,Q,hQ,hl,hk⟩

variable {N M : Plane → E3} {a b : ℝ}

lemma Monodromy.on_plane (h : Monodromy (row N a) (row M a) k)
    (hn : Continuous N) (hm : Continuous M) (hp : ∀ z, Pair (N z) (M z))
    (hnp : Function.Periodic N (1,0)) (hmp : Function.Periodic M (1,0)) :
    Monodromy (row N b) (row M b) k := by
  obtain ⟨Q,hQ,hl⟩ := lift_pair hn hm hp
  obtain ⟨l,he⟩ := lift_sign hQ (Q' := fun z => Q (z+(1,0))) (by fun_prop) hl
    (fun z => by
      have h₀ := hl (z+(1,0))
      rw [hnp,hmp] at h₀
      exact h₀)

  have ht (y : ℝ) : Monodromy (row N y) (row M y) l := by
    refine ⟨row Q y,by unfold row; fun_prop,fun _ => hl _,fun t => ?_⟩
    simpa only [row,Prod.mk_add_mk,add_zero] using he (t,y)
  obtain ⟨U,hu,h₁,h₂⟩ := ht b
  exact ⟨U,hu,h₁,fun t => by rw [h₂,h.compare (ht a)]⟩

def truncate (a b : ℝ) (z : Plane) : Plane := (z.1,max a (min b z.2))

lemma truncate_mem (hab : a ≤ b) (z : Plane) : truncate a b z ∈ band a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma truncate_fix {z : Plane} (ht : z ∈ band a b) : truncate a b z = z := by
  simp [truncate,min_eq_right ht.2,max_eq_right ht.1]

lemma truncate_periodic (a b : ℝ) (hn : Function.Periodic N (1,0)) :
    Function.Periodic (N ∘ truncate a b) (1,0) := by
  intro z
  rw [Function.comp_apply,show truncate a b (z+(1,0)) = truncate a b z+(1,0) by
    simp [truncate],hn,Function.comp_apply]

theorem Monodromy.transport (h : Monodromy (row N a) (row M a) k) (hab : a ≤ b)
    (hn : ContinuousOn N (band a b)) (hm : ContinuousOn M (band a b))
    (hp : ∀ z ∈ band a b, Pair (N z) (M z))
    (hnp : Function.Periodic N (1,0)) (hmp : Function.Periodic M (1,0)) :
    Monodromy (row N b) (row M b) k := by
  have hh : Continuous (truncate a b) := by unfold truncate; fun_prop
  have he (F : Plane → E3) (t : ℝ) (ht : t ∈ Icc a b) :
      row (F ∘ truncate a b) t = row F t := by
    ext1 s
    exact congrArg F (truncate_fix (z := (s,t)) ht)
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rw [← he N a ha,← he M a ha] at h
  rw [← he N b hb,← he M b hb]
  exact h.on_plane (hn.comp_continuous hh (truncate_mem hab)) (hm.comp_continuous hh
    (truncate_mem hab)) (fun z => hp _ (truncate_mem hab z)) (truncate_periodic _ _ hnp)
      (truncate_periodic _ _ hmp)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
