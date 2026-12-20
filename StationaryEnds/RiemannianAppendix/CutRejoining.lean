module

public import StationaryEnds.RiemannianAppendix.TorusShortLines

/-!
# Finite branches and the infinite trunk

A bounding cycle is represented by its restrictions to the adjacent
pieces. The compact branches have strictly decreasing remaining height.
On the trunk each bounding cycle has finite support. These give two
different inductions, neither of which assumes injectivity of an inclusion
from a boundary torus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set


namespace Cut

/-- The homology maps for the finite trees attached to an exhaustion.
The change of basis goes from the parent frame to the child's incoming
frame. The last condition is the necessary relation obtained by cutting
a bounding chain along the child's outgoing tori. -/
structure Branches (ι : Type*) where
  piece : ι → Piece
  entry : ∀ b, Fin (piece b).n
  child : ∀ b, ∀ j : Fin (piece b).n, j ≠ entry b → ι
  height : ι → ℕ
  down : ∀ b j hj, height (child b j hj) < height b
  side : ι → Slope →ₗ[ℚ] ℚ
  basis : ι → Slope ≃ₗ[ℚ] Slope
  cut : ∀ b v, side b v = 0 → ∃ w,
    (piece b).π w = 0 ∧ w (entry b) = basis b v ∧
    ∀ j hj, side (child b j hj) (w j) = 0

namespace Branches

variable {ι : Type*} (B : Branches ι)

/-- A collection of short representatives, with both sides measured in
the same cut units. The incoming and parent representatives are allowed
to have different slopes. -/
structure ShortEdges where
  torus : ι → Torus
  c : ι → ℝ
  through : ∀ b, (torus b).Through (c b)
  incoming : ∀ b, (torus b).Short (c b) horizontal
  parent : ∀ b, (torus b).Short (c b) (B.basis b horizontal)

/-- The algebraic induction. If an incoming line were killed by the
compact side, sharing this line at its root and survival in every
proper subtree would contradict isotropy at the root. -/
theorem survived_of_shared (hc : ∀ b, (B.piece b).Carries)
    (hshared : ∀ b, B.side b horizontal = 0 → (B.basis b horizontal).2 = 0) :
    ∀ b, B.side b horizontal ≠ 0 := by
  intro b
  induction b using (measure B.height).wf.induction with
  | h b ih =>
    intro hzero
    obtain ⟨w,hw,hentry,hchild⟩ := B.cut b horizontal hzero
    have he : (w (B.entry b)).2 = 0 := by rw [hentry]; exact hshared b hzero
    have hkill := (hc b).attached hw (B.entry b) he (fun j hj =>
      ⟨B.side (B.child b j hj), ih _ (B.down b j hj), hchild j hj⟩)
    rw [hentry] at hkill
    exact horizontal_ne ((B.basis b).injective (hkill.trans (map_zero _).symm))

/-- A short line cannot die in a finite branch. A putative death must
occur on a large-diameter torus by the compact-side estimate, where the
two short lines coincide by the intersection argument. -/
theorem survived (E : B.ShortEdges) (hc : ∀ b, (B.piece b).Carries)
    (hcompact : ∀ b, B.side b horizontal = 0 → 4 * E.c b < (E.torus b).diam) :
    ∀ b, B.side b horizontal ≠ 0 :=
  B.survived_of_shared hc (fun b hb =>
    (E.torus b).shared_line (E.through b) (E.incoming b) (E.parent b) (hcompact b hb))

end Branches

/-- Boundary incidence on the infinite path, together with the compact
branches attached at every level. The transition on each trunk edge is
arbitrary, including transformations mixing both slopes. -/
structure Trunk {ι : Type*} (B : Branches ι) where
  piece : ℕ → Piece
  entry : ∀ k, Fin (piece k).n
  exit : ∀ k, Fin (piece k).n
  distinct : ∀ k, entry k ≠ exit k
  attach : ∀ k, ∀ j : Fin (piece k).n, j ≠ entry k → j ≠ exit k → ι
  basis : ℕ → Slope ≃ₗ[ℚ] Slope

namespace Trunk

variable {ι : Type*} {B : Branches ι} (U : Trunk B)

/-- A relation on a piece after all attachments, before gluing the
incoming and outgoing tori to adjacent trunk pieces. -/
def Related (k : ℕ) (v w : Slope) : Prop :=
  ∃ a, (U.piece k).π a = 0 ∧ a (U.entry k) = v ∧ a (U.exit k) = U.basis k w ∧
    ∀ j h₁ h₂, B.side (U.attach k j h₁ h₂) (a j) = 0

theorem left_injective (hc : ∀ k, (U.piece k).Carries)
    (hs : ∀ b, B.side b horizontal ≠ 0) {k : ℕ} {v : Slope}
    (h : U.Related k v 0) : v = 0 := by
  obtain ⟨a,ha,hv,ho,hh⟩ := h
  rw [map_zero] at ho
  exact hv.symm.trans ((hc k).trunk ha (U.entry k) (U.exit k) (U.distinct k) ho
    (fun j h₁ h₂ => ⟨B.side (U.attach k j h₁ h₂),hs _,hh j h₁ h₂⟩))

theorem right_injective (hc : ∀ k, (U.piece k).Carries)
    (hs : ∀ b, B.side b horizontal ≠ 0) {k : ℕ} {v : Slope}
    (h : U.Related k 0 v) : v = 0 := by
  obtain ⟨a,ha,hi,hv,hh⟩ := h
  have he := (hc k).trunk ha (U.exit k) (U.entry k) (U.distinct k).symm hi
    (fun j h₁ h₂ => ⟨B.side (U.attach k j h₂ h₁),hs _,hh j h₂ h₁⟩)
  exact (U.basis k).injective (hv.symm.trans (he.trans (map_zero _).symm))

/-- The first nontrivial boundary class cannot be killed by any finite
singular chain in the exterior. Take the last level carrying a nonzero
boundary class of the chain. -/
theorem no_compact_relation (hc : ∀ k, (U.piece k).Carries)
    (hs : ∀ b, B.side b horizontal ≠ 0) (v : ℕ →₀ Slope)
    (h : ∀ k, U.Related k (v k) (v (k+1))) : v = 0 := by
  by_contra hv
  have hn : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  let k := v.support.max' hn
  have hk : k ∈ v.support := Finset.max'_mem _ _
  have hk' : v (k+1) = 0 := by
    by_contra h'
    have he := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h')
    exact Nat.not_succ_le_self k he
  have hh := h k
  rw [hk'] at hh
  exact Finsupp.mem_support_iff.mp hk (U.left_injective hc hs hh)

/-- The topology of the unbounded side supplies a map to rank-one
rational homology. A bounding cycle cuts into finitely many local
relations. -/
def ExteriorRelation (p : Slope →ₗ[ℚ] ℚ) : Prop :=
  ∀ w, p w = 0 → ∃ v : ℕ →₀ Slope, v 0 = w ∧ ∀ k, U.Related k (v k) (v (k+1))

/-- **Step 4.** The rank of the exterior contradicts a common carried
class in every piece together with the compact-side obstruction. -/
theorem obstruction (E : B.ShortEdges) (p : Slope →ₗ[ℚ] ℚ) (hp : U.ExteriorRelation p)
    (hb : ∀ b, (B.piece b).Carries) (hc : ∀ k, (U.piece k).Carries)
    (hcompact : ∀ b, B.side b horizontal = 0 → 4 * E.c b < (E.torus b).diam) : False := by
  apply not_injective_two_to_one p
  intro x y hxy
  have hzero : p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨v,hv,hr⟩ := hp _ hzero
  rw [U.no_compact_relation hc (B.survived E hb hcompact) v hr] at hv
  exact sub_eq_zero.mp hv.symm

end Trunk

namespace Examples

/-- A finite chain of products capped at height zero by a solid torus.
The family realizes every finite height in the induction. -/
def capEntry (n : ℕ) : Fin (if n = 0 then 1 else 2) := ⟨0,by split <;> decide⟩

def capped : Branches ℕ where
  piece n := Piece.fibered (capEntry n)
  entry n := capEntry n
  child n _ _ := n - 1
  height n := n
  down n j hj := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hj (Subsingleton.elim (α := Fin 1) _ _)
    omega
  side _ := LinearMap.fst ℚ ℚ ℚ
  basis _ := LinearEquiv.refl ℚ Slope
  cut b v hv := by
    change v.1 = 0 at hv
    refine ⟨fun _ => v, ?_,rfl,fun _ _ => hv⟩
    change Piece.fiberMap (capEntry b) (fun _ => v) = 0
    ext
    simp [Piece.fiberMap,hv]

theorem capped_survives : ∀ b, capped.side b horizontal ≠ 0 :=
  capped.survived_of_shared (fun _ => Piece.fibered_carries _) (fun _ _ => rfl)

/-- Three-boundary pieces with one capped branch at each level. -/
def productChain : Trunk capped where
  piece _ := Piece.fibered (0 : Fin 3)
  entry _ := (0 : Fin 3)
  exit _ := (1 : Fin 3)
  distinct _ := (by decide : (0:Fin 3) ≠ 1)
  attach k _ _ _ := k
  basis _ := LinearEquiv.refl ℚ Slope

theorem productChain_related (k : ℕ) (q : ℚ) :
    productChain.Related k (0,q) (0,q) := by
  refine ⟨fun _ => (0,q),?_,rfl,rfl,fun _ _ _ => rfl⟩
  change Piece.fiberMap (0 : Fin 3) (fun _ => (0,q)) = 0
  ext
  simp [Piece.fiberMap]

theorem productChain_injective (k : ℕ) (v : Slope) (h : productChain.Related k v 0) :
    v = 0 :=
  productChain.left_injective (fun _ => Piece.fibered_carries (0 : Fin 3)) capped_survives h

end Examples


end Cut

end StationaryEnds.RiemannianAppendix
