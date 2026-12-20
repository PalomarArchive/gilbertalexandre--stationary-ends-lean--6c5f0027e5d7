module

public import StationaryEnds.RiemannianAppendix.IntrinsicSlopes
public import StationaryEnds.RiemannianAppendix.CompactSide

/-!
# An obstruction to collapse on a torus exhaustion

Use the same physical cut torus on both sides of each attachment.
If a short nonzero class dies on a compact branch, the harmonic
estimate forces large diameter and hence coincidence of the two
short lines. Induction on the branch height makes this impossible.
Finite support of a bounding chain then contradicts rank one on the
unbounded side.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {K C c : ℝ}

/-- The pieces in a torus exhaustion, their incidence, and the
topological cutting maps. The compact side of each attachment is
measured in the physical metric of Step 2. -/
structure Tree (K C : ℝ) where
  ι : Type
  B : Branches ι
  U : Trunk B
  finite : ∀ b, Body (B.piece b) K
  main : ∀ n, Body (U.piece n) K
  edge : ∀ b j hj, let a := B.child b j hj
    Torus.Identification ((finite b).torus j) ((finite a).torus (B.entry a)) (B.basis a)
  attach : ∀ k j h₁ h₂, let a := U.attach k j h₁ h₂
    Torus.Identification ((main k).torus j) ((finite a).torus (B.entry a)) (B.basis a)
  seam : ∀ k, Torus.Identification ((main (k+1)).torus (U.entry (k+1)))
    ((main k).torus (U.exit k)) (U.basis k)
  compact : ∀ b, CompactSide ((finite b).torus (B.entry b))
    ((B.side b).comp (B.basis b).symm.toLinearMap) C
  exterior : Slope →ₗ[ℚ] ℚ
  relation : U.ExteriorRelation exterior

namespace Tree

variable (R : Tree K C)

theorem branch_survival (hC : 0 < C) (hsmall : 4*c*C ≤ 1/2) (hshort : c < lengthThreshold C)
    (A : ∀ b, Carried (R.finite b) c) :
    ∀ b, ∀ v ≠ (0:Slope), ((R.finite b).torus (R.B.entry b)).Rep c (R.B.basis b v) →
      R.B.side b v ≠ 0 := by
  intro b
  induction b using (measure R.B.height).wf.induction with
  | h b ih =>
    intro v hv hrep hzero
    have hn : R.B.basis b v ≠ 0 := fun e => hv ((R.B.basis b).injective
      (e.trans (map_zero _).symm))
    have hd := (R.compact b).no_short_null hC hsmall hshort hn hrep.short (by
      change R.B.side b ((R.B.basis b).symm (R.B.basis b v)) = 0
      rwa [LinearEquiv.symm_apply_apply])
    let i := R.B.entry b
    have hs := Torus.shared ((A b).through i) ((A b).rep i) hrep hd
    obtain ⟨w,hw,he,ha⟩ := R.B.cut b v hzero
    have hi : pair ((A b).v i) (w i) = 0 := by rw [he]; exact hs
    have hkill : w i = 0 := by
      refine (A b).attached hw i hi ?_
      intro j hj
      let a := R.B.child b j hj
      exact ⟨R.B.side a,ih a (R.B.down b j hj) _ ((A b).ne j)
        ((R.edge b j hj).rep ((A b).rep j)),ha _ hj⟩
    exact hn (he.symm.trans hkill)

theorem at_level {k : ℕ} (A : Carried (R.main k) c)
    (hs : ∀ b, ∀ v ≠ (0:Slope), ((R.finite b).torus (R.B.entry b)).Rep c (R.B.basis b v) →
      R.B.side b v ≠ 0)
    {v : Slope} (h : R.U.Related k v 0) : v = 0 := by
  obtain ⟨w,hw,hi,ho,ha⟩ := h
  rw [map_zero] at ho
  refine hi.symm.trans (A.trunk hw _ _ ho ?_)
  intro j hj ho'
  let a := R.U.attach k j hj ho'
  exact ⟨R.B.side a,hs a _ (A.ne j) ((R.attach k j hj ho').rep (A.rep j)),ha j hj ho'⟩

theorem obstruction (hC : 0 < C) (hsmall : 4*c*C ≤ 1/2) (hshort : c < lengthThreshold C)
    (A : ∀ b, Carried (R.finite b) c) (G : ∀ k, Carried (R.main k) c) : False := by
  have hs := R.branch_survival hC hsmall hshort A
  apply not_injective_two_to_one R.exterior
  intro x y hxy
  have hzero : R.exterior (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨v,hv,hr⟩ := R.relation _ hzero
  have he : v = 0 := by
    by_contra hn
    have hne := Finsupp.support_nonempty_iff.mpr hn
    let k := v.support.max' hne
    have hk := Finset.max'_mem v.support hne
    have ht : v (k+1) = 0 := by
      by_contra h
      exact Nat.not_succ_le_self k (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h))
    have h := hr k
    rw [ht] at h
    exact Finsupp.mem_support_iff.mp hk (R.at_level (G k) hs h)
  rw [he] at hv
  exact sub_eq_zero.mp hv.symm

def HasAnalysis (δ D : ℝ) (N r : ℕ) : Prop :=
  (∀ b, Nonempty ((R.finite b).Analysis δ D N r)) ∧
  (∀ k, Nonempty ((R.main k).Analysis δ D N r))

def Small (ε : ℝ) : Prop := (∀ b, (R.finite b).mass < ε) ∧ (∀ k, (R.main k).mass < ε)

/-- No entire torus exhaustion can have sufficiently small volume
and boundary area in every piece, for the indicated uniform controls. -/
theorem no_collapse (hK : 0 < K) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N r : ℕ) (D : ℝ), 0 < D → ∃ ε : ℝ, 0 < ε ∧
      ∀ G : Tree K C, G.HasAnalysis δ D N r → ¬ G.Small ε := by
  have hp := lengthThreshold_pos hC
  let c := min (1/(2*K)) (min (1/(8*K*C)) (lengthThreshold C / (2*K)))
  have hc : 0 < c := by unfold c; positivity
  have hscale : c < 1/K := by
    refine (min_le_left _ _).trans_lt ?_
    gcongr
    linarith
  have hsmall : 4*(K*c)*C ≤ 1/2 := by
    have hl : c ≤ 1/(8*K*C) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity)).mp hl]
  have hshort : K*c < lengthThreshold C := by
    have hl : c ≤ lengthThreshold C / (2*K) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp hl]
  obtain ⟨δ,hδ,hδ'⟩ := Body.scale hK hc
  refine ⟨δ,hδ,fun N r D hD => ⟨(short_survival N r hD).choose,
    (short_survival N r hD).choose_spec.1,?_⟩⟩
  intro G H hs
  have h₁ (b : G.ι) : Nonempty (Carried (G.finite b) (K*c)) := by
    obtain ⟨A⟩ := H.1 b
    exact ((G.finite b).carries_of_small hK hc hscale hδ' hD A
      (Fin.pos (G.B.entry b)) (hs.1 b)).select
  have h₂ (k : ℕ) : Nonempty (Carried (G.main k) (K*c)) := by
    obtain ⟨A⟩ := H.2 k
    exact ((G.main k).carries_of_small hK hc hscale hδ' hD A
      (Fin.pos (G.U.entry k)) (hs.2 k)).select
  exact G.obstruction hC hsmall hshort (fun b => Classical.choice (h₁ b))
    (fun k => Classical.choice (h₂ k))

end Tree

end Cut

end StationaryEnds.RiemannianAppendix
