module

public import StationaryEnds.RiemannianAppendix.JacobiTransport
public import StationaryEnds.RiemannianAppendix.SheetPropagation

/-!
# Projection onto a boundary torus

A loop based on the boundary and shorter than the collar width
remains inside the collar. Retract it, retaining all periods by
the collar homotopy. Combine the common iterate from the normal
sheets with the short-loop survival estimate. All boundary representatives
use the actual torus homology coordinates, with no change of basis.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {P : Type} [MetricSpace P] {K : ℝ} {A : Torus}

/-- A collar with a Lipschitz retraction in the common units of the
two pieces sharing this torus. -/
structure Collar (P : Type) [MetricSpace P] (A : Torus) (K : ℝ) where
  ι : A.T → P
  lip : LipschitzWith K.toNNReal ι
  U : Set P
  tube : ∀ q, ball (ι q) (1/K) ⊆ U
  r : P → A.T
  retract : ∀ q, r (ι q) = q
  bound : LipschitzOnWith K.toNNReal r U
  H : ℝ × P → P
  cont : ContinuousOn H (Icc (0:ℝ) 1 ×ˢ U)
  start : ∀ p ∈ U, H (0,p) = p
  finish : ∀ p ∈ U, H (1,p) = ι (r p)

namespace Collar

variable (B : Collar P A K)

def includeLoop (γ : RectLoop A.T) : RectLoop P :=
  γ.post B.lip.lipschitzOnWith (subset_univ _)

theorem project (hK : 0 < K) {q : A.T} (γ : RectLoop P) (h : γ.path 0 = B.ι q)
    (hl : γ.length < 1/K) :
    ∃ α : RectLoop A.T, α.path 0 = q ∧ α.length ≤ K * γ.length ∧
      ∀ f : C(P,Circle), winding f (B.includeLoop α) = winding f γ := by
  have h₀ : γ.path 0 ∈ γ.trace := ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩
  have hs : γ.trace ⊆ B.U := by
    intro p hp
    apply B.tube q
    rw [mem_ball,← h]
    exact (γ.dist_le hp h₀).trans_lt hl
  let α := γ.post B.bound hs
  have ha : α.path 0 = q := by
    change B.r (γ.path 0) = q
    rw [h,B.retract]
  have hc : ContinuousOn (fun z : Plane => (z.1,γ.path z.2)) square :=
    continuousOn_fst.prodMk (γ.continuous.comp continuousOn_snd
      (fun z hz => (square_mem.mp hz).2))
  let H := fun z : Plane => B.H (z.1,γ.path z.2)
  have hh : ContinuousOn H square :=
    B.cont.comp hc (fun z hz => ⟨(square_mem.mp hz).1,hs ⟨_,(square_mem.mp hz).2,rfl⟩⟩)
  let C : Cylinder P := ⟨H,hh,fun _ _ => by simp [H,γ.closed]⟩
  have hγ : EqOn C.bottom γ.path (Icc 0 1) := fun _ ht => B.start _ (hs ⟨_,ht,rfl⟩)
  have hα : EqOn C.top (B.includeLoop α).path (Icc 0 1) :=
    fun _ ht => B.finish _ (hs ⟨_,ht,rfl⟩)
  refine ⟨α,ha,?_,C.winding_same hγ hα⟩
  simpa only [Real.coe_toNNReal _ hK.le] using γ.post_length B.bound hs

end Collar

/-- The rescaled geometry of one compact piece with torus boundary.
The periods are the dual of the homology coordinates in `Y`. -/
structure Body (Y : Piece) (K : ℝ) where
  X : Type
  [metric : MetricSpace X]
  [compact : CompactSpace X]
  [measurable : MeasurableSpace X]
  [borel : BorelSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  [positive : μ.IsOpenPosMeasure]
  parameter : Fin Y.n → TorusParameter X
  periods : Periods X Y.n
  torus : Fin Y.n → Torus
  collar : ∀ i, Collar X (torus i) K
  image : ∀ i, range (collar i).ι = range (parameter i).φ
  spans : periods.Spans parameter
  inclusion : ∀ i (γ : RectLoop (torus i).T),
    Y.π (Pi.single i ((torus i).cls γ)) = periods.cls ((collar i).includeLoop γ)
  minimize : HasMinimizers X
  transport : SheetAtlas X K

attribute [instance] Body.metric Body.compact Body.measurable Body.borel Body.finite Body.positive

/-- Inputs at the chosen short-loop scale. -/
structure Body.Analysis {Y : Piece} (G : Body Y K) (δ D : ℝ) (N r : ℕ) where
  n : ℕ
  small : n ≤ N
  U : NetPartition G.X n δ
  tangential : ∀ i, U.Tangential (G.parameter i) D
  lifts : NormalLifts U G.parameter r D
  coarea : ∀ (c : Cochain n) (hc : Cocycle U.graph c),
    (∀ i j, (c i j).natAbs ≤ coefficientBound N) →
      Nonempty (Coarea G.μ G.parameter (U.map hc) D)

namespace Body

variable {Y : Piece} (G : Body Y K)

def mass := size G.μ G.parameter

theorem torus_nonempty (i : Fin Y.n) : Nonempty (G.torus i).T := by
  have h : (G.parameter i).φ 0 ∈ range (G.collar i).ι := by
    rw [G.image]
    exact mem_range_self _
  obtain ⟨q,-⟩ := h
  exact ⟨q⟩

/-- A common nonzero piece class represented through every point of
every boundary torus. The representatives need not be primitive. -/
def Carries (c : ℝ) : Prop :=
  ∃ h : Fin Y.n → ℚ, h ≠ 0 ∧ ∀ i, ∀ q : (G.torus i).T, ∃ γ : RectLoop (G.torus i).T,
    γ.path 0 = q ∧ γ.length ≤ c ∧ Y.π (Pi.single i ((G.torus i).cls γ)) = h

theorem carry (hK : 0 < K) (γ : RectLoop G.X) (hγ : G.periods.cls γ ≠ 0)
    {c : ℝ} (hc₀ : 0 < c) (hc : c < 1/K)
    (hsmall : γ.length ≤ (SheetAtlas.rejoin hK hc₀).choose) : G.Carries (K*c) := by
  obtain ⟨k,hk,hs⟩ := (SheetAtlas.rejoin hK hc₀).choose_spec.2 G.minimize G.transport γ hsmall
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  refine ⟨(k:ℚ) • G.periods.cls γ,smul_ne_zero hk' hγ,fun i q => ?_⟩
  obtain ⟨β,hβ,hb,he⟩ := hs ((G.collar i).ι q)
  obtain ⟨α,ha,hl,hp⟩ := (G.collar i).project hK β hβ (hb.trans_lt hc)
  refine ⟨α,ha,hl.trans (mul_le_mul_of_nonneg_left hb hK.le),?_⟩
  rw [G.inclusion]
  ext j
  simp [Periods.cls,hp,he]

/-- First choose the desired common cut length, then a net scale. -/
theorem scale (hK : 0 < K) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ 15*δ ≤ (SheetAtlas.rejoin hK hc).choose := by
  have h := (SheetAtlas.rejoin hK hc).choose_spec.1
  exact ⟨(SheetAtlas.rejoin hK hc).choose / 15,by positivity,by linarith⟩

theorem carries_of_small (hK : 0 < K) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1/K)
    {δ : ℝ} (hscale : 15*δ ≤ (SheetAtlas.rejoin hK hc₀).choose)
    {N r : ℕ} {D : ℝ} (hD : 0 < D) (A : G.Analysis δ D N r)
    (hn : 0 < Y.n) (hsmall : G.mass < (short_survival N r hD).choose) :
    G.Carries (K*c) := by
  obtain ⟨γ,hγ,h⟩ := (short_survival N r hD).choose_spec.2 G.parameter G.periods A.U hn
    A.small G.spans G.minimize A.tangential A.lifts A.coarea hsmall
  exact G.carry hK γ h hc₀ hc (hγ.le.trans hscale)


end Body

end Cut

end StationaryEnds.RiemannianAppendix
