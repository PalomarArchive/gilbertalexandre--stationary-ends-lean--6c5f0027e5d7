module

public import StationaryEnds.UnrestrictedUniqueness
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Exact shifts without a decay condition

Closed one-forms on a three-dimensional exterior are exact. First cover a
cubical exterior by its six supporting half-spaces. Choose the constants of
the primitives on four faces against the top, and on the bottom against one
side. Triple overlaps then make all the constants consistent. To return to
an arbitrary norm ball we extend inwards through supporting half-spaces,
matching differences of primitives after a common dilation.
-/

@[expose] public section

namespace StationaryEnds.Exterior

open Filter Topology Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}

def Primitive (β : E → E →L[ℝ] ℝ) (U : Set E) (p : E → ℝ) : Prop :=
  ∀ x ∈ U, HasFDerivAt p (β x) x

structure Closed (β : E → E →L[ℝ] ℝ) (U : Set E) : Prop where
  diff : DifferentiableOn ℝ β U
  symm : ∀ x ∈ U, ∀ u v, fderiv ℝ β x u v = fderiv ℝ β x v u

variable {β : E → E →L[ℝ] ℝ} {U V W : Set E} {p q : E → ℝ}

theorem Closed.primitive (h : Closed β W) (ho : IsOpen U) (hc : Convex ℝ U) (hs : U ⊆ W) :
    ∃ p, Primitive β U p :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho (h.diff.mono hs)
    fun x hx => h.symm x (hs hx)

theorem Primitive.adjust (hp : Primitive β U p) (hq : Primitive β V q)
    (ho : IsOpen (U ∩ V)) (hc : Convex ℝ (U ∩ V)) :
    ∃ c : ℝ, ∀ x ∈ U ∩ V, p x = q x + c :=
  ho.exists_eq_add_of_fderiv_eq hc.isPreconnected
    (fun x hx => (hp x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (hq x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => (hp x hx.1).fderiv.trans (hq x hx.2).fderiv.symm)

theorem Primitive.glue {ι : Type*} (A : ι → Set E) (f : ι → E → ℝ)
    (ho : ∀ i, IsOpen (A i)) (hc : ∀ x ∈ U, ∃ i, x ∈ A i)
    (hp : ∀ i, Primitive β (A i) (f i))
    (ha : ∀ i j, EqOn (f i) (f j) (A i ∩ A j)) :
    ∃ p, Primitive β U p := by
  classical
  let p (x : E) := if h : ∃ i, x ∈ A i then f h.choose x else 0
  refine ⟨p, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hc x hx
  apply (hp i x hi).congr_of_eventuallyEq
  filter_upwards [(ho i).mem_nhds hi] with y hy
  have hh : ∃ j, y ∈ A j := ⟨i, hy⟩
  dsimp only [p]
  rw [dite_eq_left hh]
  exact ha _ _ ⟨hh.choose_spec, hy⟩

abbrev Face := Fin 3 × Bool
abbrev Coords := Fin 3 → ℝ

def faceMap (e : E ≃L[ℝ] Coords) (i : Face) : E →L[ℝ] ℝ :=
  let L := (ContinuousLinearMap.proj i.1).comp e.toContinuousLinearMap
  if i.2 then L else -L

def side (e : E ≃L[ℝ] Coords) (R : ℝ) (i : Face) : Set E :=
  {x | R < faceMap e i x}

variable {e : E ≃L[ℝ] Coords}

theorem side_open (e : E ≃L[ℝ] Coords) (R : ℝ) (i : Face) : IsOpen (side e R i) :=
  isOpen_lt continuous_const (faceMap e i).continuous

theorem side_convex (e : E ≃L[ℝ] Coords) (R : ℝ) (i : Face) : Convex ℝ (side e R i) :=
  convex_halfSpace_gt (faceMap e i).isLinear R

theorem side_mem (e : E ≃L[ℝ] Coords) (R : ℝ) (i : Face) (x : E) :
    x ∈ side e R i ↔ R < if i.2 then e x i.1 else -e x i.1 := by
  simp only [side, mem_ofPred_eq, faceMap]
  cases i.2 <;> rfl

theorem same_face {i j : Face} (hR : 0 ≤ R) (hij : i.1 = j.1)
    {x : E} (hx : x ∈ side e R i ∩ side e R j) : i = j := by
  obtain ⟨a, s⟩ := i
  obtain ⟨b, t⟩ := j
  change a = b at hij
  subst b
  simp only [mem_inter_iff, side_mem] at hx
  cases s <;> cases t <;> simp at hx ⊢ <;> linarith

private theorem corner {i j k : Face} (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hjk : j.1 ≠ k.1) :
    (side e R i ∩ side e R j ∩ side e R k).Nonempty := by
  let b (a : Face) : ℝ := if a.2 then R + 1 else -(R + 1)
  let v (l : Fin 3) : ℝ := if l = i.1 then b i else if l = j.1 then b j else b k
  refine ⟨e.symm v, ?_⟩
  have h (a : Face) : R < if a.2 then b a else -b a := by
    unfold b
    cases a.2 <;> simp
  simpa only [mem_inter_iff, side_mem, ContinuousLinearEquiv.apply_symm_apply, v,
    ite_true, ite_false, hij.symm, hik.symm, hjk.symm] using And.intro (And.intro (h i) (h j)) (h k)

abbrev Agree (e : E ≃L[ℝ] Coords) (R : ℝ) (p : Face → E → ℝ) (i j : Face) : Prop :=
  EqOn (p i) (p j) (side e R i ∩ side e R j)

private theorem agree_symm {p : Face → E → ℝ} {i j : Face} (h : Agree e R p i j) :
    Agree e R p j i := fun _ hx => (h ⟨hx.2, hx.1⟩).symm

private theorem agree_via {p : Face → E → ℝ} {i j k : Face}
    (hd : ∀ i, Primitive β (side e R i) (p i))
    (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hjk : j.1 ≠ k.1)
    (hi : Agree e R p i k) (hj : Agree e R p j k) : Agree e R p i j := by
  obtain ⟨x, ⟨hxi, hxj⟩, hxk⟩ := corner (e := e) (R := R) hij hik hjk
  obtain ⟨c, hc⟩ := (hd i).adjust (hd j) ((side_open _ _ _).inter (side_open _ _ _))
    ((side_convex _ _ _).inter (side_convex _ _ _))
  have he : p i x = p j x := (hi ⟨hxi, hxk⟩).trans (hj ⟨hxj, hxk⟩).symm
  have hc0 : c = 0 := by linarith [hc x ⟨hxi, hxj⟩]
  intro y hy
  simpa [hc0] using hc y hy

private theorem compatible {p : Face → E → ℝ} (hR : 0 ≤ R)
    (hd : ∀ i, Primitive β (side e R i) (p i))
    (ht : ∀ i : Face, i.1 ≠ 0 → Agree e R p i (0, true))
    (hb : Agree e R p (0, false) (1, true)) : ∀ i j, Agree e R p i j := by
  have lateral (i j : Face) (hi : i.1 ≠ 0) (hj : j.1 ≠ 0) : Agree e R p i j := by
    by_cases hij : i.1 = j.1
    · intro x hx
      rw [same_face hR hij hx]
    exact agree_via hd hij hi hj (ht i hi) (ht j hj)
  have bottom (i : Face) (hi : i.1 ≠ 0) (hi' : i.1 ≠ 1) : Agree e R p (0, false) i :=
    agree_via hd hi.symm (by decide) hi' hb (lateral i _ hi (by decide))
  have polar (i j : Face) (hi : i.1 = 0) (hj : j.1 ≠ 0) : Agree e R p i j := by
    obtain ⟨a, s⟩ := i
    change a = 0 at hi
    subst a
    cases s
    · by_cases hj' : j.1 = 1
      · have hj2 : j.1 ≠ 2 := by omega
        exact agree_via hd hj.symm (by decide) hj2 (bottom (2, true) (by decide) (by decide))
          (lateral j _ hj (by decide))
      · exact bottom j hj hj'
    · exact agree_symm (ht j hj)
  intro i j
  by_cases hi : i.1 = 0
  · by_cases hj : j.1 = 0
    · intro x hx
      rw [same_face hR (hi.trans hj.symm) hx]
    exact polar _ _ hi hj
  by_cases hj : j.1 = 0
  · exact agree_symm (polar j i hj hi)
  exact lateral i j hi hj

theorem cubical (e : E ≃L[ℝ] Coords) (hR : 0 ≤ R)
    (h : Closed β {x | R < ‖e x‖}) : ∃ p, Primitive β {x | R < ‖e x‖} p := by
  have hsub (i : Face) : side e R i ⊆ {x | R < ‖e x‖} := by
    intro x hx
    have hv := norm_le_pi_norm (e x) i.1
    rw [Real.norm_eq_abs] at hv
    apply lt_of_lt_of_le ((side_mem _ _ _ _).mp hx)
    split
    · exact (le_abs_self _).trans hv
    · exact (neg_le_abs _).trans hv
  have hcover (x : E) (hx : x ∈ {x | R < ‖e x‖}) : ∃ i, x ∈ side e R i := by
    by_contra! hn
    refine (show R < ‖e x‖ from hx).not_ge ((pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_)
    have h1 := hn (i, true)
    have h2 := hn (i, false)
    simp [side_mem] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  choose f hf using fun i => h.primitive (side_open e R i) (side_convex e R i) (hsub i)
  choose c hc using fun i => (hf (0, true)).adjust (hf i)
    ((side_open _ _ _).inter (side_open _ _ _)) ((side_convex _ _ _).inter (side_convex _ _ _))
  let P (i : Face) (x : E) := f i x + c i
  have hP (i) : Primitive β (side e R i) (P i) := fun x hx => (hf i x hx).add_const _
  obtain ⟨d, hd⟩ := (hP (1, true)).adjust (hP (0, false))
    ((side_open _ _ _).inter (side_open _ _ _)) ((side_convex _ _ _).inter (side_convex _ _ _))
  let p (i : Face) (x : E) := if i = (0, false) then P i x + d else P i x
  have hp (i) : Primitive β (side e R i) (p i) := by
    by_cases hi : i = (0, false)
    · intro x hx
      simp only [p, hi, ite_true]
      exact (hP _ x (hi ▸ hx)).add_const _
    · simpa only [p, hi, ite_false] using hP i
  refine Primitive.glue _ p (side_open e R) hcover hp (compatible hR hp ?_ ?_)
  · intro i hi x hx
    have hn : i ≠ (0, false) := fun he => hi (congrArg Prod.fst he)
    have hi' := hc i x ⟨hx.2, hx.1⟩
    have h0 := hc (0, true) x ⟨hx.2, hx.2⟩
    simp [p, P, hn]
    linarith
  · intro x hx
    simpa [p] using (hd x ⟨hx.2, hx.1⟩).symm

/-- Exactness on the entire norm exterior, without an asymptotic gauge assumption. -/
theorem exact_exterior (e : E ≃L[ℝ] Coords) (hR : 0 ≤ R) (h : Closed β {x | R < ‖x‖}) :
    ∃ p, Primitive β {x | R < ‖x‖} p := by
  let C := ‖e.toContinuousLinearMap‖
  let D := ‖e.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := norm_nonneg _
  have hD : 0 ≤ D := norm_nonneg _
  have hsub : {x | C * R < ‖e x‖} ⊆ {x | R < ‖x‖} := by
    intro x hx
    have hs : ‖e x‖ ≤ C * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
    exact lt_of_mul_lt_mul_left ((show C * R < ‖e x‖ from hx).trans_le hs) hC
  obtain ⟨f, hf⟩ := cubical e (mul_nonneg hC hR) (β := β)
    ⟨h.diff.mono hsub, fun _ hx => h.symm _ (hsub hx)⟩
  let t := 1 + C * D
  have ht : 1 ≤ t := le_add_of_nonneg_right (mul_nonneg hC hD)
  have hmap (x : E) (hx : R < ‖x‖) : C * R < ‖e (t • x)‖ := by
    have hx0 := (hR.trans_lt hx).ne'
    have hx' : x ≠ 0 := norm_ne_zero_iff.mp hx0
    have he : 0 < ‖e x‖ := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hx')
    have hs : ‖x‖ ≤ D * ‖e x‖ := by
      simpa [D] using e.symm.toContinuousLinearMap.le_opNorm (e x)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)]
    dsimp only [t]
    linarith [mul_le_mul_of_nonneg_left (hx.le.trans hs) hC]
  let A := {L : E →L[ℝ] ℝ // ‖L‖ ≤ 1}
  let U (L : A) := {x | R < L.val x}
  have ho (L : A) : IsOpen (U L) := isOpen_lt continuous_const L.val.continuous
  have hc (L : A) : Convex ℝ (U L) := convex_halfSpace_gt L.val.isLinear R
  have hinc (L : A) : U L ⊆ {x | R < ‖x‖} := by
    intro x hx
    have hl := (L.val.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) L.property)
    rw [Real.norm_eq_abs] at hl
    exact (show R < L.val x from hx).trans_le ((le_abs_self _).trans hl)
  have hcover (x : E) (hx : x ∈ {x | R < ‖x‖}) : ∃ L, x ∈ U L := by
    have hx' := show R < ‖x‖ from hx
    obtain ⟨L, hL, he⟩ := exists_dual_vector ℝ x (hR.trans_lt hx').ne'
    refine ⟨⟨L, hL.le⟩, ?_⟩
    change R < L x
    simpa [he] using hx'
  have htp (L : A) (x : E) (hx : x ∈ U L) : t • x ∈ U L := by
    change R < L.val (t • x)
    rw [map_smul, smul_eq_mul]
    have hh : R < L.val x := hx
    exact hh.trans_le (le_mul_of_one_le_left (hR.trans hh.le) ht)
  choose p hp using fun L => h.primitive (ho L) (hc L) (hinc L)
  let P (L : A) (x : E) := f (t • x) - p L (t • x) + p L x
  refine Primitive.glue U P ho hcover ?_ ?_
  · intro L x hx
    have hscale : HasFDerivAt (fun y => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id _).const_smul t
    have h1 := (hf _ (hmap x (hinc L hx))).comp (f := fun y => t • y) x hscale
    have h2 := (hp L _ (htp L x hx)).comp (f := fun y => t • y) x hscale
    simpa only [P, Function.comp_def, sub_self, zero_add] using
      (h1.fun_sub h2).fun_add (hp L x hx)
  · intro i j x hx
    obtain ⟨c, he⟩ := (hp i).adjust (hp j) ((ho i).inter (ho j)) ((hc i).inter (hc j))
    unfold P
    rw [he x hx, he _ ⟨htp _ x hx.1, htp _ x hx.2⟩]
    ring

theorem shift_exact (e : E ≃L[ℝ] Coords) {α₁ α₂ : E → E →L[ℝ] ℝ} (hR : 0 ≤ R)
    (h₁ : DifferentiableOn ℝ α₁ {x | R < ‖x‖}) (h₂ : DifferentiableOn ℝ α₂ {x | R < ‖x‖})
    (hd : ∀ x, R < ‖x‖ → ∀ u v,
      fderiv ℝ α₁ x u v - fderiv ℝ α₁ x v u = fderiv ℝ α₂ x u v - fderiv ℝ α₂ x v u) :
    ∃ f : E → ℝ, ∀ x, R < ‖x‖ → HasFDerivAt f (α₁ x - α₂ x) x := by
  refine exact_exterior e hR (β := fun y => α₁ y - α₂ y) ⟨h₁.sub h₂, ?_⟩
  intro x hx u v
  have hn := (isOpen_lt continuous_const continuous_norm).mem_nhds (show R < ‖x‖ from hx)
  rw [fderiv_fun_sub ((h₁ x hx).differentiableAt hn) ((h₂ x hx).differentiableAt hn)]
  simp only [_root_.sub_apply]
  linarith [hd x hx u v]

end

end StationaryEnds.Exterior
