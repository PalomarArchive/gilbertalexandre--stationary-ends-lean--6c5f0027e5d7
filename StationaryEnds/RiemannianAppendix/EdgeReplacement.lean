module

public import StationaryEnds.RiemannianAppendix.LoopPeriods

/-!
# Recovering the prescribed periods

Evaluate the original circle map on minimizing edges with fixed lifts
at all vertices. The discrepancy on a triangle is a short loop. At
every subdivision point join the loop to its assigned vertex. The
resulting quadrilateral has short perimeter too. These two cancellations
prove that the uniformly bounded replacement has the original winding
modulo two on every rectifiable loop.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

variable {P : Type*} [MetricSpace P] {n : ℕ} {δ : ℝ}

def KillsShort (f : C(P,Circle)) (c : ℝ) : Prop :=
  ∀ γ : RectLoop P, γ.length < c → winding f γ = 0

namespace NetPartition

variable (U : NetPartition P n δ)

/-- The partition interpolant as a continuous map. -/
def map {c : Cochain n} (hc : Cocycle U.graph c) : C(P,Circle) :=
  ⟨U.circle c,U.cont_circle hc⟩

theorem near_on_arc (γ : RectLoop P) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hl : eVariationOn γ.path (Icc a b) ≤ ENNReal.ofReal (δ/2)) (t : ℝ) (ht : t ∈ Icc a b) :
    0 < U.ψ (U.near (γ.path a)) (γ.path t) := by
  apply U.positive
  have hd := (γ.finite.mono (Icc_subset_Icc ha hb)).dist_le ht
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hl' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rw [ENNReal.toReal_ofReal (by linarith [U.pos])] at hl'
  linarith [U.pos,U.close (γ.path a),
    dist_triangle (γ.path t) (γ.path a) (U.center (U.near (γ.path a)))]

/-- A polygon step evaluated in the local lifts of the interpolant. -/
theorem step {c : Cochain n} (hc : Cocycle U.graph c)
    (γ : RectLoop P) {v : ℝ → ℝ} (hv : Lift γ.path (U.map hc) v 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : eVariationOn γ.path (Icc a b) ≤ ENNReal.ofReal (δ/2)) :
    (v b - U.localValue c (U.near (γ.path b)) (γ.path b)) -
      (v a - U.localValue c (U.near (γ.path a)) (γ.path a)) =
      c (U.near (γ.path a)) (U.near (γ.path b)) := by
  let i := U.near (γ.path a)
  have hk : Lift γ.path (U.map hc) (U.localValue c i ∘ γ.path) a b :=
    ⟨((U.cont_localValue c i).comp_continuousOn γ.continuous).mono (Icc_subset_Icc ha hb),
      fun t ht => U.value_of_positive hc (U.near_on_arc γ ha hb hl t ht)⟩
  have he := (hv.restrict ha hb).diff_eq hk hab
  simp only [Function.comp_apply,i] at he
  linarith [U.overlap hc (U.near_on_arc γ ha hb hl b (right_mem_Icc.mpr hab))
    (U.positive_near (γ.path b))]

end NetPartition

/-- Chosen minimizing paths and representative values of a circle map.
Only their real rises and integer edge corrections are retained. -/
structure EdgeData (f : C(P,Circle)) where
  rise : P → P → ℝ
  way : ∀ x y, Way f x y (dist x y) (rise x y)
  rep : P → ℝ
  label : P → P → ℤ
  cast : ∀ x y, (label x y : ℝ) = rise x y - (rep y - rep x)

theorem HasMinimizers.edges (H : HasMinimizers P) (f : C(P,Circle)) : Nonempty (EdgeData f) := by
  choose r hr using H.way f
  choose a ha using fun x => QuotientAddGroup.mk_surjective (f x)
  have he : ∀ x y, ∃ k : ℤ, (k:ℝ) = r x y - (a y - a x) := by
    intro x y
    have h : ((r x y - (a y - a x) : ℝ) : Circle) = 0 := by
      rw [AddCircle.coe_sub,AddCircle.coe_sub,(hr x y).endpoints,ha,ha,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    exact ⟨k,by simpa using hk⟩
  choose k hk using he
  exact ⟨r,hr,a,k,hk⟩

namespace EdgeData

variable {f : C(P,Circle)} (D : EdgeData f) (U : NetPartition P n δ)

def cochain (i j : Fin n) : ℤ :=
  if dist (U.center i) (U.center j) < 5*δ then D.label (U.center i) (U.center j) else 0

theorem on_edge {i j : Fin n} (h : (i,j) ∈ U.graph) :
    (D.cochain U i j : ℝ) = D.rise (U.center i) (U.center j) -
      (D.rep (U.center j) - D.rep (U.center i)) := by
  change dist (U.center i) (U.center j) < 5*δ at h
  rw [cochain,ite_eq_left h,D.cast]

theorem cocycle (hs : KillsShort f (15*δ)) : Cocycle U.graph (D.cochain U) := by
  constructor
  · intro i j
    by_cases h : dist (U.center i) (U.center j) < 5*δ
    · have h' : dist (U.center j) (U.center i) < 5*δ := by rw [dist_comm]; exact h
      have hz := ((D.way (U.center i) (U.center j)).trans
        (D.way (U.center j) (U.center i))).zero_of_short (by linarith [U.pos] : _ < 15*δ) hs
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_neg,D.on_edge U h,D.on_edge U h']
      linarith
    · simp [cochain,dist_comm (U.center j),h]
  · intro i j k hij hjk hki
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,Int.cast_add,Int.cast_zero,D.on_edge U hij,D.on_edge U hjk,D.on_edge U hki]
    change dist (U.center i) (U.center j) < 5*δ at hij
    change dist (U.center j) (U.center k) < 5*δ at hjk
    change dist (U.center k) (U.center i) < 5*δ at hki
    have hz := (((D.way (U.center i) (U.center j)).trans
      (D.way (U.center j) (U.center k))).trans (D.way (U.center k) (U.center i))).zero_of_short
      (by linarith : _ < 15*δ) hs
    linarith

/-- Each arc and the three minimizing connectors form a loop of
perimeter below `15δ`. Its winding vanishes, so its real rises cancel. -/
theorem step (hs : KillsShort f (15*δ)) (γ : RectLoop P) {u : ℝ → ℝ}
    (hu : Lift γ.path f u 0 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : eVariationOn γ.path (Icc a b) ≤ ENNReal.ofReal (δ/2)) :
    (u b + D.rise (γ.path b) (U.center (U.near (γ.path b))) -
      D.rep (U.center (U.near (γ.path b)))) -
    (u a + D.rise (γ.path a) (U.center (U.near (γ.path a))) -
      D.rep (U.center (U.near (γ.path a)))) =
      D.cochain U (U.near (γ.path a)) (U.near (γ.path b)) := by
  have he := U.edge (U.near_on_arc γ ha hb hl b (right_mem_Icc.mpr hab))
    (U.positive_near (γ.path b))
  rw [D.on_edge U he]
  change dist (U.center (U.near (γ.path a))) (U.center (U.near (γ.path b))) < 5*δ at he
  have h := Way.of_arc hu γ.continuous ha hab hb (by linarith [U.pos]) hl
  have hz := ((((D.way (γ.path a) (U.center (U.near (γ.path a)))).symm.trans h).trans
    (D.way (γ.path b) (U.center (U.near (γ.path b))))).trans
    (D.way (U.center (U.near (γ.path a))) (U.center (U.near (γ.path b)))).symm).zero_of_short
      (by linarith [U.close (γ.path a),U.close (γ.path b),U.pos] : _ < 15*δ) hs
  linarith

private theorem telescope (v : ℝ → ℝ) (t : ℕ → ℝ) (N : ℕ) (ht : t 0 = 0) (ht' : t N = 1)
    (w : ℤ) (hw : (w:ℝ) = v 1 - v 0) (c : ℕ → ℤ)
    (h : ∀ i < N, v (t (i+1)) - v (t i) = (c i : ℝ)) :
    w = ∑ i ∈ Finset.range N, c i := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum,hw]
  have he := Finset.sum_range_sub (fun i => v (t i)) N
  rw [ht,ht'] at he
  rw [← he]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

/-- Prescribed mod-two periods, evaluated by actual path lifting. -/
theorem period (hs : KillsShort f (15*δ)) {c : Cochain n} (hc : Cocycle U.graph c)
    (he : residue c = residue (D.cochain U)) (γ : RectLoop P) :
    (winding (U.map hc) γ : ZMod 2) = winding f γ := by
  obtain ⟨N,t,ht,ht',hm⟩ := γ.subdivision (show 0 < δ/2 by linarith [U.pos])
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous f.continuous
  obtain ⟨v,hv⟩ := Lift.exists_lift γ.continuous (U.map hc).continuous
  let J := fun i => U.near (γ.path (t i))
  let x := fun s => U.center (U.near (γ.path s))
  let G := fun s => u s + D.rise (γ.path s) (x s) - D.rep (x s)
  let L := fun s => v s - U.localValue c (U.near (γ.path s)) (γ.path s)
  have h₁ : (winding f γ : ℝ) = G 1 - G 0 := by
    rw [winding_eq _ _ hu]
    unfold G x
    rw [γ.closed]
    ring
  have h₂ : (winding (U.map hc) γ : ℝ) = L 1 - L 0 := by
    rw [winding_eq _ _ hv]
    unfold L
    rw [γ.closed]
    ring
  rw [telescope G t N ht ht' _ h₁ (fun i => D.cochain U (J i) (J (i+1))) (by
      intro i hi
      obtain ⟨a,b,d,e⟩ := hm i hi
      exact D.step U hs γ hu a b d e),
    telescope L t N ht ht' _ h₂ (fun i => c (J i) (J (i+1))) (by
      intro i hi
      obtain ⟨a,b,d,e⟩ := hm i hi
      exact U.step hc γ hv a b d e),Int.cast_sum,Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun he (J i)) (J (i+1)))


end EdgeData

/-- Bound chosen before the piece, the original map or the net. -/
def coefficientBound (N : ℕ) := (bounded_cocycle N).choose

/-- Replace an arbitrary continuous map with a bounded partition
interpolant in its mod-two class. -/
theorem NetPartition.replacement (U : NetPartition P n δ) (H : HasMinimizers P)
    {N : ℕ} (hn : n ≤ N) (f : C(P,Circle)) (hs : KillsShort f (15*δ)) :
    ∃ (c : Cochain n) (hc : Cocycle U.graph c),
      (∀ i j, (c i j).natAbs ≤ coefficientBound N) ∧
      ∀ γ : RectLoop P, (winding (U.map hc) γ : ZMod 2) = winding f γ := by
  obtain ⟨D⟩ := H.edges f
  obtain ⟨c,hc,he,hb⟩ := (bounded_cocycle N).choose_spec n hn U.graph _ (D.cocycle U hs)
  exact ⟨c,hc,hb,D.period U hs hc he⟩


end Cut

end StationaryEnds.RiemannianAppendix
