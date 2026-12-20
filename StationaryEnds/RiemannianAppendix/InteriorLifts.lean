module

public import StationaryEnds.RiemannianAppendix.PieceLiftPair

/-!
# Normal charts away from the boundary
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)

open Kernel Straighten

variable {b c ρ M ℓ : ℝ}

include Q in
theorem interior_lifts (hx : x ∈ J.S) (hb : 0 < b) (hℓ : 0 < ℓ)
    (hc : ℓ*3 ≤ c) (hd : ρ ≤ b*ℓ)
    (hm : ∀ z ∈ closedBall (0:E3) 3, JetAt liftOrder M (ℓ • (id : E3 → E3)) z)
    (hfar : ∀ i, ∀ y ∈ J.surface i, 3*(b*ℓ) * decade n J.k < dist x y) :
    Nonempty (J.LiftPair x b c ρ M) := by
  obtain ⟨E⟩ := Exponential.nonempty h C x
  have hR := decade_pos n J.k
  have hsize (z) (hz : z ∈ closedBall (0:E3) 3) : ‖ℓ • z‖ ≤ ℓ * 3 := by
    rw [norm_smul,Real.norm_of_nonneg hℓ.le]
    exact mul_le_mul_of_nonneg_left (by simpa using hz) hℓ.le
  refine ⟨x,hx,E,fun _ => ℓ • id,fun _ => by simp,fun _ z hz => ?_,fun _ => hm,
    fun _ z hz => ?_,fun y _ hxy => ?_,fun i y hy hxy => ?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (hsize z hz).trans hc
  · let y := Φ (chart E b (decade n J.k) (ℓ • z))
    have hy : dist y x ≤ 3*(b*ℓ) * decade n J.k :=
      (chart_distance E h hb hR _).trans
        ((mul_le_mul_of_nonneg_left (hsize z hz) (mul_pos hb hR).le).trans (by linarith))
    change y ∈ J.S
    by_contra hno
    obtain ⟨p⟩ := Segment.exists_of_length C h Q.length x y
    obtain ⟨t,ht,hf⟩ := p.crosses hx hno
    obtain ⟨i,hi⟩ := mem_iUnion.mp (J.parts.union.symm.subset hf)
    have h₁ := p.lip 0 t
    rw [p.start,zero_sub,abs_neg,abs_of_nonneg ht.1,dist_comm x y] at h₁
    exact (not_lt_of_ge (h₁.trans
      ((mul_le_of_le_one_right dist_nonneg ht.2).trans hy))) (hfar i _ hi)
  · obtain ⟨u,hu,he⟩ := J.chart_ball Q E hb
      (hxy.trans (mul_le_mul_of_nonneg_right hd hR.le))
    refine ⟨ℓ⁻¹ • u,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hℓ.le,
        inv_mul_le_iff₀ hℓ,mul_one]
      simpa using hu
    · change Φ (chart E b (decade n J.k) (ℓ • ℓ⁻¹ • u)) = y
      rwa [smul_inv_smul₀ hℓ.ne']
  · have h₁ : ρ ≤ 3*(b*ℓ) := by linarith [mul_pos hb hℓ]
    exact False.elim ((not_lt_of_ge
      (hxy.trans (mul_le_mul_of_nonneg_right h₁ hR.le))) (hfar i _ hy))

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
