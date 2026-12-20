module

public import StationaryEnds.RiemannianAppendix.BlowdownMatchedCells

/-!
# Sharp two-sided transport at a tangent cell

The normal contraction and its saturated complement compare a pair
of tangent cells. Passing to arbitrarily small relative enlargements
removes the linearization error without requiring a second derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

lemma mesh_stretch {B : ℝ} (hB : 0 < B) : Tendsto (stretch B) mesh mesh := by
  have ht : Tendsto (fun d => B*d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using! ((continuous_const.mul continuous_id :
        Continuous (fun d => B*d)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [eventually_mem_nhdsWithin] with d hd
      exact mul_pos hB hd
  intro U hU
  change ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, (B*d,n) ∈ U
  exact ht.eventually (eventually_curry_iff.mp hU)

variable [MeasurableSpace X] {μ : Measure X}
  {A M : ℝ × ℕ → Set X} {a b B : ℝ}

omit [MetricSpace X] in
lemma growth_stretch (h : Growth μ S A a) (hB : 0 < B) :
    Growth μ S (A ∘ stretch B) (a * B^3) := by
  have hh := ((show Tendsto _ _ _ from h).comp (mesh_stretch hB)).mul_const (B^3)
  apply hh.congr'
  filter_upwards [mesh_pos] with q hq
  simp only [Function.comp_apply,mass,stretch,mul_pow]
  field_simp

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] {v r₀ l R : ℝ}

theorem transport_tangent (hS : Tendsto S atTop atTop)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (hl : 0 < l) (hl' : l < 1) (hR : 0 < R)
    (ha : Growth μ S A a) (hb : Growth μ S M b)
    (hA : ∀ᶠ q in mesh, MeasurableSet (A q) ∧ A q ⊆ window o r₀ (R * S q.2))
    (hM : ∀ᶠ q in mesh, M q ⊆ window o r₀ (l * (R * S q.2)))
    (hf : ∀ B > (1:ℝ), ∀ᶠ q in mesh, ∀ u ∈ A q, ∀ z,
      Match o r₀ 1 l u z → z ∈ M (stretch B q))
    (hr : ∀ B > (1:ℝ), ∀ᶠ q in mesh, ∀ z ∈ M q, ∀ u,
      Match o r₀ l 1 z u → u ∈ A (stretch B q)) :
    b = l^3 * a := by
  obtain ⟨C,hc⟩ := hal l ⟨hl,hl'⟩
  have hm {u : X} (hu : u ∈ (closedBall o r₀)ᶜ \ C.cut) :
      Match o r₀ 1 l u (C.f u) :=
    Match.normal C (div_one _).symm hl one_pos hu (hc u hu)
  have hs := (hS.comp mesh_snd).eventually (eventually_gt_atTop 0)
  have he := mesh_excess hS hvol r₀ hl hR
  have ht (B : ℝ) (hB : 1 < B) :
      b ≤ l^3 * (a*B^3) ∧ l^3 * a ≤ b*B^3 := by
    have h₀ := zero_lt_one.trans hB
    have hd := mesh_stretch h₀
    have h₁ := Tendsto.const_mul (l^3) (show Tendsto _ _ _ from ha)
    have h₂ := (Tendsto.const_mul (l^3) (show Tendsto _ _ _ from growth_stretch ha h₀)).add he
    rw [add_zero] at h₂
    refine ⟨le_of_tendsto_of_tendsto hb h₂ ?_,
      le_of_tendsto_of_tendsto h₁ (growth_stretch hb h₀) ?_⟩
    · filter_upwards [hd.eventually hA,hM,hr B hB,mesh_pos,hs] with q hq hw hu hq' hs'
      have h := move_upper hl hl'.le C hq.2 hw hq.1
        (fun x hx hz => hu _ hz _ (hm hx).symm)
      have h' := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h
        (pow_nonneg (le_of_lt hs') 3)) (pow_nonneg hq'.le 3)
      rw [add_div,add_div,mul_div_assoc,mul_div_assoc] at h'
      exact h'
    · filter_upwards [hA,hd.eventually hM,hf B hB,mesh_pos,hs] with q hq hw hu hq' hs'
      have h := move_lower hl hl'.le C hq.2 hw hq.1
        (fun x hx => hu _ hx.1 _ (hm ⟨(hq.2 hx.1).2,hx.2⟩))
      have h' := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h
        (pow_nonneg (le_of_lt hs') 3)) (pow_nonneg hq'.le 3)
      rw [mul_div_assoc,mul_div_assoc] at h'
      exact h'
  have hl₁ : Tendsto (fun B => l^3*(a*B^3)) (𝓝[>] (1:ℝ)) (𝓝 (l^3*a)) :=
    by simpa using (show ContinuousWithinAt (fun B => l^3*(a*B^3)) (Ioi (1:ℝ)) 1
      by fun_prop).tendsto
  have hl₂ : Tendsto (fun B => b*B^3) (𝓝[>] (1:ℝ)) (𝓝 b) :=
    by simpa using (show ContinuousWithinAt (fun B => b*B^3) (Ioi (1:ℝ)) 1 by fun_prop).tendsto
  exact le_antisymm (ge_of_tendsto hl₁ (eventually_mem_nhdsWithin.mono fun B hB => (ht B hB).1))
    (ge_of_tendsto hl₂ (eventually_mem_nhdsWithin.mono fun B hB => (ht B hB).2))

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
