module

public import StationaryEnds.RiemannianAppendix.TorusPeriods

/-!
# Separating one torus by a bounded circle map

Take integral cohomology coordinates represented by circle maps.
Boundary generation is an explicit integral spanning condition on
the winding matrix. Its reduction modulo two is injective on the dual.
When all short loops have zero class, replace every mod-two character
by a bounded map. Small area makes the restriction to each torus
isotropic, and an endomorphism of the coefficient space selects one
torus at a time.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology


namespace Cut

abbrev Characters (b : ℕ) := Fin b → ZMod 2

abbrev Periods (P : Type*) [MetricSpace P] (b : ℕ) := Fin b → C(P,Circle)

variable {P : Type*} [MetricSpace P] {b n N : ℕ} {δ D : ℝ}

namespace Periods

variable (H : Periods P b) (T : Fin b → TorusParameter P)

/-- Rational coordinates of the homology class, using the dual basis. -/
def cls (γ : RectLoop P) (i : Fin b) : ℚ := winding (H i) γ

/-- The boundary generators span the full integral lattice. -/
def Spans : Prop :=
  ∀ i : Fin b, ∃ r : Fin b × Fin 2 → ℤ, ∀ k,
    ∑ e, r e * winding (H k) ((T e.1).generators e.2) = if i = k then 1 else 0

def character (a : Characters b) : C(P,Circle) where
  toFun x := ∑ i, (a i).val • (H i) x
  continuous_toFun := continuous_finsetSum _ (fun i _ => (H i).continuous.nsmul _)

theorem character_winding (a : Characters b) (γ : RectLoop P) :
    winding (H.character a) γ = ∑ i, ((a i).val : ℤ) * winding (H i) γ := by
  choose v hv using fun i => Lift.exists_lift γ.continuous (H i).continuous
  let u := fun t => ∑ i, (a i).val • v i t
  have h : Lift γ.path (H.character a) u 0 1 := by
    refine ⟨continuousOn_finsetSum _ (fun i _ => (hv i).cont.const_smul (a i).val),?_⟩
    intro t ht
    unfold u
    rw [QuotientAddGroup.mk_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [AddCircle.coe_nsmul,(hv i).coe t ht])
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ h]
  unfold u
  rw [← Finset.sum_sub_distrib,Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [Int.cast_mul,Int.cast_natCast,winding_eq _ _ (hv i),mul_sub,nsmul_eq_mul,nsmul_eq_mul])

theorem kills (a : Characters b) {c : ℝ} (hs : ∀ γ : RectLoop P, γ.length < c → H.cls γ = 0) :
    KillsShort (H.character a) c := by
  intro γ hγ
  rw [H.character_winding]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h : (winding (H i) γ : ℚ) = 0 := congrFun (hs γ hγ) i
  rw [show winding (H i) γ = 0 by exact_mod_cast h,mul_zero]

/-- Reduction of the winding matrix modulo two. -/
def restrictions : Characters b →ₗ[ZMod 2] Fin b → Characters 2 where
  toFun a i j := ∑ k, a k * (winding (H k) ((T i).generators j) : ZMod 2)
  map_add' a d := by
    ext i j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a d := by
    ext i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem restrictions_eq (a : Characters b) (i : Fin b) :
    H.restrictions T a i = (T i).restriction (H.character a) := by
  ext j
  simp [restrictions,TorusParameter.restriction,H.character_winding]

theorem injective (h : H.Spans T) : Function.Injective (H.restrictions T) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  ext i
  obtain ⟨r,hr⟩ := h i
  have hr' (k : Fin b) :
      (∑ e, (r e : ZMod 2) * winding (H k) ((T e.1).generators e.2)) =
        if i = k then 1 else 0 := by
    have h' := congrArg (fun n : ℤ => (n:ZMod 2)) (hr k)
    simpa only [Int.cast_sum,Int.cast_mul,apply_ite Int.cast,Int.cast_one,Int.cast_zero] using h'
  calc
    a i = ∑ k, a k * (if i = k then 1 else 0) := by simp
    _ = ∑ e, (r e : ZMod 2) * H.restrictions T a e.1 e.2 := by
      simp_rw [← hr',Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      change _ = (r e : ZMod 2) * (∑ k, a k * winding (H k) ((T e.1).generators e.2))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = 0 := by simp [ha]

end Periods

/-- An injective restriction into `b` isotropic pairs separates every
one of the `b` boundary components. -/
theorem isolate (R : Characters b →ₗ[ZMod 2] Fin b → Characters 2)
    (hi : Function.Injective R) (hp : ∀ a d i, cup2 (R a i) (R d i) = 0) (m : Fin b) :
    ∃ a, R a m ≠ 0 ∧ ∀ i ≠ m, R a i = 0 := by
  have detect (i : Fin b) : ∃ j, ∀ a, R a i j = 0 → R a i = 0 := by
    by_cases h : ∀ a, R a i = 0
    · exact ⟨0,fun a _ => h a⟩
    push Not at h
    obtain ⟨a,ha⟩ := h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    refine ⟨j,fun d hd => ?_⟩
    rcases cup2_isotropic_pair _ _ (hp a d i) with h | h | h
    · exact (ha h).elim
    · exact h
    · exact (hj ((congrFun h j).trans hd)).elim
  choose j hj using detect
  let Q : Characters b →ₗ[ZMod 2] Characters b :=
    { toFun := fun a i => R a i (j i)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hQ : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    apply hi
    rw [map_zero]
    exact funext (fun i => hj i a (congrFun ha i))
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hQ (Pi.single m 1)
  refine ⟨a,?_,fun i hi => hj i a ((congrFun ha i).trans (Pi.single_eq_of_ne hi _))⟩
  intro h
  have e : R a m (j m) = 1 := (congrFun ha m).trans (Pi.single_eq_same _ _)
  simp [h] at e

/-- A uniform area threshold depends only on the net size bound
and the tangential partition estimates. -/
def wedgeCost (N : ℕ) (D : ℝ) := (N:ℝ)^2 * (coefficientBound N : ℝ)^2 * D

theorem Periods.select (H : Periods P b) (T : Fin b → TorusParameter P) (h : H.Spans T)
    (U : NetPartition P n δ) (hn : n ≤ N) (hm : HasMinimizers P)
    (hD : 0 ≤ D) (ht : ∀ i, U.Tangential (T i) D)
    (hsmall : ∀ i, wedgeCost N D * (T i).area < 1)
    (hs : ∀ γ : RectLoop P, γ.length < 15*δ → H.cls γ = 0) (m : Fin b) :
    ∃ (c : Cochain n) (hc : Cocycle U.graph c),
      (∀ i j, (c i j).natAbs ≤ coefficientBound N) ∧
      (T m).restriction (U.map hc) ≠ 0 ∧ ∀ i ≠ m, (T i).restriction (U.map hc) = 0 := by
  choose c hc hb hw using fun a => U.replacement hm hn (H.character a) (H.kills a hs)
  have eq (a : Characters b) (i : Fin b) :
      H.restrictions T a i = (T i).restriction (U.map (hc a)) := by
    rw [H.restrictions_eq]
    exact funext (fun j => (hw a ((T i).generators j)).symm)
  have hp (a d : Characters b) (i : Fin b) :
      cup2 (H.restrictions T a i) (H.restrictions T d i) = 0 := by
    rw [eq,eq]
    apply (ht i).isotropic (hc a) (hc d) (hb a) (hb d)
    refine lt_of_le_of_lt ?_ (hsmall i)
    unfold wedgeCost
    have := (T i).area_nonneg
    gcongr
  obtain ⟨a,ha,ha'⟩ := isolate _ (H.injective T h) hp m
  exact ⟨c a,hc a,hb a,by rwa [← eq],fun i hi => (eq a i).symm.trans (ha' i hi)⟩


end Cut

end StationaryEnds.RiemannianAppendix
