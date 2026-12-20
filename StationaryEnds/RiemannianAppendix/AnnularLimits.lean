module

public import StationaryEnds.RiemannianAppendix.ClosedAnnulus

/-!
# Smooth convergence for prescribed centers and dyadic shells

The diagonal selection works along the entire sequence. A chart at
each early index can be any smooth translated copy of the same model.
Every sufficiently late index satisfies the simultaneous estimates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown

namespace Blowdown

theorem translated_shell (p : E3) :
    ∃ e : ShellChart, RegularShell e ∧ p ∈ e.F '' standardAnnulus := by
  let u := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  let f := fun z : E3 => z + (p-u)
  have hf : ∀ x ∈ shell, RegularAt f x := by
    intro x _
    refine ⟨by unfold f; fun_prop,?_⟩
    have hd : fderiv ℝ f x = ContinuousLinearMap.id ℝ E3 :=
      ((hasFDerivAt_id x).add_const (p-u)).fderiv
    rw [hd]
    exact fun _ _ h => h
  obtain ⟨e,he,hs,_,hc,hi⟩ := shell_chart (F := f)
    (fun _ _ _ _ h => add_right_cancel h) hf
  refine ⟨e,⟨hs,hc,hi,?_,?_⟩,?_⟩
  · let : CompactSpace standardAnnulus := isCompact_iff_compactSpace.mp standardAnnulus_compact
    have hh : standardAnnulus ⊆ e.F.source := by rw [hs]; exact standardAnnulus_subset
    exact (e.F.continuousOn.mono hh).domRestrict.isClosedEmbedding fun x y h =>
      Subtype.ext (e.F.injOn (hh x.property) (hh y.property) h)
  · rw [he]
    exact fun _ hx => (hf _ (standardAnnulus_subset hx)).2
  exact ⟨u,by simp [standardAnnulus,hu]; norm_num,by rw [he]; unfold f; abel⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {v η : ℝ}

theorem sequential_shells (ha : LocalAnnuli μ Φ o (ExtendedJets g))
    (hv : 0 < v) {S : ℕ → ℝ} {p : ℕ → E3}
    (hS : Tendsto S atTop atTop) (hp : ∀ n, Pass μ Φ o v (S n) (p n)) :
    ∃ e : ℕ → ShellChart, (∀ n, p n ∈ (e n).F '' standardAnnulus) ∧
      SmoothAnnularLimit Φ o g S e := by
  obtain ⟨k,hk,h⟩ := diagonal_budget (ha v hv)
  let j := k ∘ S
  let Q := fun n e => RescaledShell μ Φ o (S n) (chartError (j n)) e ∧ ExtendedJets g (j n) (S n) e
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hS.eventually h)
  have H (n : ℕ) : ∃ e : ShellChart, RegularShell e ∧ p n ∈ e.F '' standardAnnulus ∧
      (N ≤ n → Q n e) := by
    by_cases hn : N ≤ n
    · obtain ⟨e,he,hr,hj⟩ := hN n hn _ (hp n).2.1 (hp n).2.2
      have hre := regularShell_of_jets hj
      refine ⟨e,hre,hre.covers hr.radial (chartError_le _) he ?_ ?_,fun _ => ⟨hr,hj⟩⟩
      · rw [(hp n).2.1,div_self (hp n).1.ne']; norm_num
      rw [(hp n).2.1,div_self (hp n).1.ne']; norm_num
    obtain ⟨e,hs,he⟩ := translated_shell (p n)
    exact ⟨e,hs,he,fun h => (hn h).elim⟩
  choose e he hm hj using H
  have hq : ∀ᶠ n in atTop, Q n (e n) := eventually_atTop.mpr ⟨N,hj⟩
  exact ⟨e,hm,smooth_limit (hk.comp hS) he (tendsto_chartError.comp (hk.comp hS))
    (hq.mono fun _ hh => hh.1.radial) (hq.mono fun _ hh => hh.2)⟩

variable [ProperSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

theorem dyadic_shells (ha : LocalAnnuli μ Φ o (ExtendedJets g))
    {N : ℕ} (hN : 0 < N) (hc : ShellCover o N) (hv : 0 < v)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hη : 0 < η) (hη' : η < π * 4 / 3 / 2 * (1/20) ^ 3) :
    ∃ (A : ShellChain) (p : ℕ → E3),
      A.r = (fun x => dist (Φ x) o) ∧ SmoothAnnularLimit Φ o g A.S A.e ∧
      (∀ j, Pass μ Φ o η (A.S j) (p j) ∧ p j ∈ (A.e j).F '' standardAnnulus ∧
        p (j+1) ∈ (A.e j).F '' standardAnnulus) ∧
      ∀ᶠ j in atTop, ∀ x, 1 ≤ dist (Φ x) o / A.S j → dist (Φ x) o / A.S j ≤ 5 / 2 →
        x ∈ (A.e j).F '' standardAnnulus ∧ (3 / 2 ≤ dist (Φ x) o / A.S j →
          x ∈ (A.e (j+1)).F '' standardAnnulus) := by
  obtain ⟨A,k,p,hr,hk,hp,hb⟩ := ha.chain hv hN hc hvol hη hη'
  have hj (j) : ExtendedJets g (k j) (A.S j) (A.e j) := (hp j).2.2.2.2.2
  have hs (j) := regularShell_of_jets (hj j)
  have hd (j) : (A.e j).Radial (fun x => dist (Φ x) o) (A.S j) (A.ε j) := by
    rw [← hr]
    exact A.radial j
  refine ⟨A,p,hr,smooth_limit hk hs A.limit (Eventually.of_forall hd)
    (Eventually.of_forall hj),fun j => ?_,?_⟩
  · obtain ⟨he,hv',hm,hm',_,_⟩ := hp j
    have h₀ : dist (Φ (p j)) o = A.S j := by rw [← he,hr]
    have h₁ : dist (Φ (p j)) o / A.S j = 1 := by rw [h₀,div_self (A.S_pos j).ne']
    have h₂ : dist (Φ (p (j+1))) o / A.S j = 2 := by
      have hh := (hp (j+1)).1
      rw [hr,A.S_succ] at hh
      change dist (Φ (p (j+1))) o = _ at hh
      rw [hh,mul_div_cancel_right₀ _ (A.S_pos j).ne']
    exact ⟨⟨A.S_pos j,h₀,hv'⟩,
      (hs j).covers (hd j) (A.small j) hm (by linarith) (by linarith),
      (hs j).covers (hd j) (A.small j) hm' (by linarith) (by linarith)⟩
  rw [hr] at hb
  filter_upwards [hb] with j hband x hx hy
  obtain ⟨h₁,h₂⟩ := hband x hx hy
  refine ⟨(hs j).covers (hd j) (A.small j) h₁ (by linarith) (by linarith),fun hz => ?_⟩
  have hh : dist (Φ x) o / A.S (j+1) = (dist (Φ x) o / A.S j) / 2 := by
    rw [A.S_succ]; ring
  exact (hs _).covers (hd _) (A.small _) (h₂ hz) (by linarith) (by linarith)

end Blowdown

end StationaryEnds.RiemannianAppendix
