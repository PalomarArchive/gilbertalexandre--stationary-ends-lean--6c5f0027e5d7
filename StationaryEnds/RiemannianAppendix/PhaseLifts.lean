module

public import StationaryEnds.RiemannianAppendix.PhaseSlope

/-!
# A common physical regular band for the piece and its boundary

The same family of bounded lifts tests both interior derivatives
and relative boundary derivatives. Apply the uniform scalar Sard
estimate only once to all of them.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.NormalLifts

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
variable {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} (C : MetricConnection g)
variable {P : Type} [MetricSpace P] {n m b r : ℕ} {δ R M : ℝ} {S : Set X}
variable {T : NetPartition P n δ} {Y : Fin b → TorusParameter P}
variable {c : Cochain n} {e : P → X}
variable {f : E3 → ℝ} {D : E3 → E3 →L[ℝ] ℝ}

variable (L : NormalLifts T Y r M) (hM : 0 < M) (hc : Cocycle T.graph c)
variable (he : range e = S) (hcont : Continuous e)
variable (hd : ∀ p q, dist (e p) (e q) ≤ R * dist p q)
variable (hf : Spin.SmoothPhase (Φ ⁻¹' S) f D)
variable (hm : ∀ p, (f (Φ.symm (e p)) : Circle) = T.map hc p)

include hM hc he hcont hd hf hm

omit [MeasurableSpace X] [ProperSpace X] in
theorem physical_representative (hR : 0 < R) (i : Fin r)
    {x : E3} (hx : x ∈ closedBall (0:E3) 1) :
    let η := Φ.symm ∘ e ∘ L.φ i
    ContinuousAt η x ∧
    (∀ᶠ q in 𝓝 x, dist (Φ (η q)) (Φ (η x)) ≤ R * M * dist q x) ∧
    ∃ u, DifferentiableAt ℝ u (η x) ∧ fderiv ℝ u (η x) = D (η x) ∧
      ∀ᶠ q in 𝓝 x, (L.lift c i q : Circle) = (u (η q) : Circle) := by
  let η := Φ.symm ∘ e ∘ L.φ i
  have hη : ContinuousAt η x :=
    (Φ.symm.continuous.comp (hcont.comp (L.cont hM i))).continuousAt
  have hp : η x ∈ Φ ⁻¹' S := by
    simp only [η,mem_preimage,Function.comp_apply,Φ.apply_symm_apply,← he,mem_range_self]
  obtain ⟨u,hu,hu'⟩ := hf _ hp
  refine ⟨hη,?_,u,hu.differentiableAt (by simp),hu'.self_of_nhds.2,?_⟩
  · filter_upwards with q
    simp only [Function.comp_apply,Φ.apply_symm_apply,mul_assoc]
    exact (hd _ _).trans (mul_le_mul_of_nonneg_left (L.distortion i q x) hR.le)
  filter_upwards [hη.eventually hu',((T.cont (L.idx i)).comp (L.cont hM i)).continuousAt
    (lt_mem_nhds (L.region i _ hx))] with q hq hq'
  exact (T.value_of_positive hc hq').trans ((hm _).symm.trans hq.1)


variable (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hR : 0 < R)
variable (hn : n ≤ m) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound m)

include C h ha hR hn hb

theorem physical_level {t a w : ℝ} (hw : 0 < w) (ht : t ∈ Icc a (a+w))
    (hi : ∀ i, Sard.StrongOn (L.lift c i) a w)
    {z : E3} (hz : z ∈ Φ ⁻¹' S) (ht' : (f z : Circle) = (t : Circle)) :
    ∃ u, g z u u = 1 ∧ w/M ≤ R * |D z u| := by
  obtain ⟨p,hp⟩ := he.symm.subset hz
  obtain ⟨i,x,hx,hp'⟩ := L.cover p
  let η := Φ.symm ∘ e ∘ L.φ i
  have hh : η x = z := by simp [η,hp',hp]
  subst z
  obtain ⟨hη,hl,u,hu,he',hv⟩ := L.physical_representative hM hc he hcont hd hf hm hR i hx
  have hdiff := (L.lift_bound hM hn hb i).diff (ball_subset_closedBall (Sard.small_ball hx))
  have he'' : (L.lift c i x : Circle) = (t : Circle) :=
    (T.value_of_positive hc (L.region i _ hx)).trans ((hm _).symm.trans ht')
  obtain ⟨v,hg,hb',_⟩ := PhasePatch.unit_of_pull C h ha hu hdiff hv hη hR hw hM hl
    (hi i x hx t ht he'')
  exact ⟨v,hg,by rw [← he']; exact hb'⟩


theorem physical_boundary {t a w : ℝ} (hw : 0 < w) (ht : t ∈ Icc a (a+w))
    (hi : ∀ i, Sard.StrongOn (L.lift c i) a w)
    {z : E3} (j : Fin b) (q : Plane) (hz : Φ.symm (e ((Y j).φ q)) = z)
    (ht' : (f z : Circle) = (t : Circle)) {l : E3 → ℝ}
    (hl₁ : DifferentiableAt ℝ l z) (hl₂ : fderiv ℝ l z ≠ 0)
    (hl₃ : ∀ y, l (Φ.symm (e ((Y j).φ y))) = 0) :
    ∃ u, g z u u = 1 ∧ fderiv ℝ l z u = 0 ∧ w/M ≤ R * |D z u| := by
  obtain ⟨i,x,hx,hp',hs⟩ := L.boundary j q
  let η := Φ.symm ∘ e ∘ L.φ i
  have hh : η x = z := by simp only [η,Function.comp_apply,hp',hz]
  clear hz
  subst z
  obtain ⟨hη,hl,u,hu,he',hv⟩ := L.physical_representative hM hc he hcont hd hf hm hR i hx
  have hdiff := (L.lift_bound hM hn hb i).diff (ball_subset_closedBall (Sard.small_ball hx))
  have he'' : (L.lift c i x : Circle) = (t : Circle) :=
    (T.value_of_positive hc (L.region i _ hx)).trans ((hm _).symm.trans ht')
  have hz' : ∀ᶠ y in 𝓝 x, l (η y) = 0 := by
    filter_upwards [hs] with y hy
    obtain ⟨p,hp⟩ := hy
    simp only [η,Function.comp_apply,← hp,hl₃]
  obtain ⟨v,hg,hv',hb'⟩ := PhasePatch.tangent_of_pull C h ha hu hdiff hv hη hR hw hM hl
    (hi i x hx t ht he'') hl₁ hl₂ hz'
  exact ⟨v,hg,hv',by rw [← he']; exact hb'⟩

end Cut.NormalLifts

end StationaryEnds.RiemannianAppendix
