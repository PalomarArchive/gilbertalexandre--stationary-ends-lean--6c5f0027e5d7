module

public import StationaryEnds.CommonPotential

/-!
# Radial metric equation over a Banach scale

The two radial averages invert the appropriate shifts of the Euler
operator. The resulting metric solves the radial equation in the
weakest algebra. Its radial derivative and factored trace both live in
the middle algebra.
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

def E : S.V →L[ℝ] S.W := ∑ i, S.down (S.x i) • S.d i

lemma E_apply (f : S.V) : S.E f = ∑ i, S.down (S.x i) * S.d i f := by
  simp [E]

structure Laws : Prop where
  J : S.Radial S.J
  L : S.Radial S.L
  coord : ∀ i, S.E (S.x i) = S.down (S.x i)
  mul : ∀ f g, S.E (f*g) = S.E f * S.down g + S.down f * S.E g
  one : ∀ f, S.E (S.J f) + S.down (S.J f) = S.down f
  two : ∀ f, S.E (S.L f) + 2*S.down (S.L f) = S.down f

def Q (u : Pair S.U) (a : Inner S.V) :=
  -(2:ℝ) • (S.PiU u • (S.s • S.g a - S.X) +
    (2:ℝ) • (S.s • KopR S.s S.x (S.g a) (S.gi a) (S.H u))) +
  (1/2:ℝ) • (S.Wf a * S.gi a * S.Wf a)

variable {S}
namespace Laws

variable (h : S.Laws)

include h

lemma const : S.E 1 = 0 := by
  have hh := h.mul 1 1
  rw [one_mul,map_one S.down,mul_one,one_mul] at hh
  linear_combination (norm := abel) -hh

lemma X (i j : I) : S.E (S.X i j) = 2*S.down (S.X i j) := by
  rw [Scale.X,vecMulVec_apply,h.mul,h.coord,h.coord,map_mul,two_mul]

lemma s : S.E S.s = 2*S.down S.s := by
  unfold Scale.s dotProduct
  rw [map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h.X i i

lemma trace {a : Inner S.V} (ha : a ∈ S.constraint) (hi : IsUnit (S.g a)) :
    (S.gi a * S.Wf a).trace = S.s * S.sigma a := by
  have hh : S.gi a * S.X = S.X := by
    rw [Scale.X,mul_vecMulVec,S.inverse_gauge h.L ha hi]
  have ht : S.X.trace = S.s := rfl
  rw [Wf,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hh,trace_add,trace_smul,
    trace_smul,ht,smul_eq_mul,smul_eq_mul,sigma]
  ring

lemma algebra {a : Inner S.V} (u : Pair S.U) (ha : a ∈ S.constraint)
    (hi : IsUnit (S.g a)) :
    S.s • (S.rhs u a).1 + (S.rhs u a).2 • S.X = S.Q u a := by
  have he : a.1 *ᵥ S.x = -a.2 • S.x := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left ha.2
  exact radial_metric_identity S.s (S.PiU u) a.2 S.x a.1 (S.g a) (S.gi a) (S.H u)
    rfl he ha.1 (S.inverse_gauge h.L ha hi) (S.gi_symm ha)


lemma E_g (a : Inner S.V) : (S.g a).map S.E = (S.Wf a).map S.down := by
  ext i j
  have hi : S.E ((1: Mat S.V) i j) = 0 := by
    simp [Matrix.one_apply,apply_ite S.E,h.const]
  simp only [Matrix.map_apply,g,shift,Wf,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,hi,zero_add,h.mul,h.s,h.X,map_mul]
  linear_combination S.down S.s * h.two (a.1 i j) + S.down (S.X i j) * h.two a.2

lemma E_W {u : Pair S.U} {a : Inner S.V} (ha : a ∈ S.constraint)
    (hi : IsUnit (S.g a)) (he : S.phi (u,a) = a) :
    (S.Wf a).map S.E - (S.Wf a).map S.down = (S.Q u a).map S.down := by
  rw [← h.algebra u ha hi]
  have hA (i j : I) : S.E (a.1 i j) + S.down (a.1 i j) = S.down ((S.rhs u a).1 i j) := by
    have hh : S.J ((S.rhs u a).1 i j) = a.1 i j :=
      congrArg (fun b : Inner S.V => b.1 i j) he
    exact hh ▸ h.one ((S.rhs u a).1 i j)
  have hz : S.E a.2 + S.down a.2 = S.down (S.rhs u a).2 := by
    have hh : S.J (S.rhs u a).2 = a.2 := congrArg Prod.snd he
    exact hh ▸ h.one (S.rhs u a).2
  ext i j
  simp only [Matrix.map_apply,Matrix.sub_apply,Wf,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,map_add,h.mul,h.s,h.X,map_mul]
  linear_combination S.down S.s * hA i j + S.down (S.X i j) * hz

end Laws

def output (S : Scale) (a : Pair S.U → Inner S.V) (u : Pair S.U) :=
  (S.Wf (a u),S.g (a u)-1,S.sigma (a u))

/-- The radial Einstein–Ernst equations with the inverse and the
radial trace factored inside the middle space. -/
structure MetricAt (S : Scale) (u : Pair S.U) (a : Inner S.V) : Prop where
  fixed : S.phi (u,a) = a
  symmetric : (S.g a)ᵀ = S.g a
  inverse : S.gi a * S.g a = 1
  denominator : Ring.inverse (S.denominator u) * S.denominator u = 1
  gauge : S.g a *ᵥ S.x = S.x
  gaugeInv : S.gi a *ᵥ S.x = S.x
  trace : (S.gi a * S.Wf a).trace = S.s * S.sigma a
  W : (S.g a).map S.E = (S.Wf a).map S.down
  radial : (S.Wf a).map S.E - (S.Wf a).map S.down = (S.Q u a).map S.down

theorem Laws.solution (h : S.Laws) :
    ∃ a : Pair S.U → Inner S.V,
      Bound 2 a ∧ Bound 2 (S.output a) ∧ Bound 3 (S.source a) ∧
      ∀ᶠ u in 𝓝 0, S.MetricAt u (a u) := by
  obtain ⟨a,ha,he,ho,hf⟩ := S.controlled h.J h.L
  have hu : Bound 1 (fun y : Pair S.U => y) := Bound.one analyticAt_id rfl
  have hd : AnalyticAt ℝ S.denominator 0 :=
    analyticAt_const.add (((Bound.const S.s).mul (S.up_bound hu)).scale 4).analytic
  have hd₀ : S.denominator 0 = 1 := by simp [denominator,p]
  have hg₀ : S.g (a 0) = 1 := by rw [ha.at_zero (by decide),S.g_zero]
  refine ⟨a,ha,ho,hf,?_⟩
  filter_upwards [he,Bound.units (S.g_bound ha).analytic hg₀,Bound.units hd hd₀]
    with u hu hg hd'
  exact ⟨hu.1,S.g_symm hu.2,Ring.inverse_mul_cancel _ hg,Ring.inverse_mul_cancel _ hd',
    S.gauge h.L hu.2,S.inverse_gauge h.L hu.2 hg,h.trace hu.2 hg,h.E_g _,h.E_W hu.2 hg hu.1⟩

/-- Banach-scale estimate with a single radius and a single constant
for the metric data and potential source. -/
theorem Laws.common (h : S.Laws) :
    ∃ (a : Pair S.U → Inner S.V) (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        AnalyticOnNhd ℝ (S.output a) (Metric.closedBall 0 δ) ∧
        AnalyticOnNhd ℝ (S.source a) (Metric.closedBall 0 δ) ∧
        (∀ u, ‖u‖ ≤ δ → S.MetricAt u (a u) ∧
          ‖S.output a u‖ ≤ C * δ^2 ∧ ‖S.source a u‖ ≤ C * δ^3 ∧
          ((S.lap u.1,S.lap u.2) = S.source a u ↔
            S.lapG (a u) u.1 = S.coeff u (a u) * S.down (S.up u.1) ∧
            S.lapG (a u) u.2 = S.coeff u (a u) * S.down (S.up u.2))) ∧
        ∀ u v, ‖u‖ ≤ δ → ‖v‖ ≤ δ →
          ‖S.output a u-S.output a v‖ ≤ C * δ * ‖u-v‖ ∧
          ‖S.source a u-S.source a v‖ ≤ C * δ^2 * ‖u-v‖ := by
  obtain ⟨a,_,ho,hf,he⟩ := h.solution
  obtain ⟨C,r,hC,hr,h₁⟩ := ho.estimates
  obtain ⟨D,s,hD,hs,h₂⟩ := hf.estimates
  obtain ⟨t,ht,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨a,max C D,min r (min s t),lt_max_of_lt_left hC,by positivity,?_⟩
  intro δ hδ h
  obtain ⟨hr',hs',ht'⟩ := (le_min_iff.trans (and_congr_right (fun _ => le_min_iff))).mp h
  obtain ⟨ha,hb,hc⟩ := h₁ δ hδ hr'
  obtain ⟨hd,he',hf'⟩ := h₂ δ hδ hs'
  refine ⟨ha,hd,?_,?_⟩
  · intro u hu
    refine ⟨hh (show u ∈ Metric.closedBall (0:Pair S.U) t by simpa using hu.trans ht'),
      (hb u hu).trans ?_,(he' u hu).trans ?_,S.source_iff _ _⟩
    · gcongr; exact le_max_left _ _
    gcongr; exact le_max_right _ _
  intro u v hu hv
  have hm := hc u v hu hv
  rw [pow_one] at hm
  refine ⟨hm.trans ?_,(hf' u v hu hv).trans ?_⟩
  · gcongr; exact le_max_left _ _
  gcongr; exact le_max_right _ _

end Scale

end StationaryEnds.Common
