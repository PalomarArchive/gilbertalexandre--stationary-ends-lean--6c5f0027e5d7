module

public import StationaryEnds.RiemannianAppendix.PlanarPeriods

/-!
# Boundary integrals from partition estimates

A parametrized torus comes with a positive area density. The two
coordinate loops are rectifiable. Smooth partitions on the torus
produce smooth real lifts on its cover. A pointwise bound on wedges
of partition differentials then forces the mod-two restriction image
to be isotropic when the area is small.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory


namespace Cut

variable {P : Type*} [MetricSpace P] {n N : ℕ} {δ D : ℝ}

/-- Coordinates on a boundary torus in the piece, with unit periods. -/
structure TorusParameter (P : Type*) [MetricSpace P] where
  φ : Plane → P
  cont : Continuous φ
  first : ∀ z, φ (z + (1,0)) = φ z
  second : ∀ z, φ (z + (0,1)) = φ z
  fibers : ∀ x y, φ x = φ y → ∃ k l : ℤ, y = x + ((k:ℝ),(l:ℝ))
  horizontal : BoundedVariationOn (fun t => φ (t,0)) (Icc 0 1)
  vertical : BoundedVariationOn (fun t => φ (0,t)) (Icc 0 1)
  density : Plane → ℝ
  positive : ∀ z, 0 < density z
  regular : Continuous density

namespace TorusParameter

variable (T : TorusParameter P)

def area := ∫ z in square, T.density z

theorem area_nonneg : 0 ≤ T.area := integral_nonneg (fun z => (T.positive z).le)

def meridian : RectLoop P where
  path t := T.φ (t,0)
  continuous := (T.cont.comp (by fun_prop : Continuous (fun t : ℝ => (t,(0:ℝ))))).continuousOn
  closed := by simpa using (T.first (0,0)).symm
  finite := T.horizontal

def longitude : RectLoop P where
  path t := T.φ (0,t)
  continuous := (T.cont.comp (by fun_prop : Continuous (fun t : ℝ => ((0:ℝ),t)))).continuousOn
  closed := by simpa using (T.second (0,0)).symm
  finite := T.vertical

def generators : Fin 2 → RectLoop P := ![T.meridian,T.longitude]

def restriction (f : C(P,Circle)) (j : Fin 2) : ZMod 2 := winding f (T.generators j)

theorem lifts (f : C(P,Circle)) :
    ∃ F : Plane → ℝ, Continuous F ∧ ∀ z, (F z : Circle) = f (T.φ z) := by
  let g : C(Plane,Circle) := ⟨_,f.continuous.comp T.cont⟩
  obtain ⟨e,he⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F,⟨-,h⟩,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g 0 e he
  exact ⟨F,F.continuous,congrFun h⟩

theorem shift {F : Plane → ℝ} (hF : Continuous F) (f : C(P,Circle))
    (he : ∀ z, (F z : Circle) = f (T.φ z)) (v : Plane) (hv : ∀ z, T.φ (z+v) = T.φ z) (z : Plane) :
    F (z+v) = F z + (F v - F 0) := by
  have h : (fun x => F (x+v) - F x) = fun _ => F v - F 0 := by
    refine (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
      (by fun_prop) continuous_const ?_ 0 (by simp)
    ext x
    change ((F (x+v) - F x : ℝ) : Circle) = ((F v - F 0 : ℝ) : Circle)
    have hv₀ : T.φ v = T.φ 0 := by simpa using hv 0
    rw [AddCircle.coe_sub,AddCircle.coe_sub,he,he,he,he,hv,hv₀,sub_self,sub_self]
  have hz : F (z+v) - F z = F v - F 0 := congrFun h z
  linarith

theorem periods {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (f : C(P,Circle))
    (he : ∀ z, (F z : Circle) = f (T.φ z)) :
    PeriodicLift F (winding f T.meridian) (winding f T.longitude) := by
  have hf := hF.continuous
  have h₁ : Lift T.meridian.path f (fun t => F (t,0)) 0 1 :=
    ⟨(show Continuous (fun t => F (t,0)) by fun_prop).continuousOn,fun t _ => he _⟩
  have h₂ : Lift T.longitude.path f (fun t => F (0,t)) 0 1 :=
    ⟨(show Continuous (fun t => F (0,t)) by fun_prop).continuousOn,fun t _ => he _⟩
  exact ⟨hF,fun z => by rw [winding_eq _ _ h₁]; exact T.shift hf f he _ T.first z,
    fun z => by rw [winding_eq _ _ h₂]; exact T.shift hf f he _ T.second z⟩

end TorusParameter

namespace NetPartition

variable (U : NetPartition P n δ) (T : TorusParameter P)

/-- Tangential regularity and the bound on two coframe components of
the partition differentials in the area measure of the torus. -/
structure Tangential (D : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (U.ψ i ∘ T.φ)
  wedge_le : ∀ i j, ∀ z ∈ square,
    |wedge (U.ψ i ∘ T.φ) (U.ψ j ∘ T.φ) z| ≤ D * T.density z

variable {F G : Plane → ℝ} {c d : Cochain n}

theorem local_real (hc : Cocycle U.graph c) (hF : Continuous F)
    (he : ∀ z, (F z : Circle) = U.map hc (T.φ z)) (z : Plane) :
    ∃ (i : Fin n) (a : ℝ), F =ᶠ[𝓝 z] fun y => U.localValue c i (T.φ y) + a := by
  let i := U.near (T.φ z)
  let u := U.localValue c i ∘ T.φ
  have h₁ := U.positive_near (T.φ z)
  have h₂ : ∀ᶠ y in 𝓝 z, 0 < U.ψ i (T.φ y) :=
    ((U.cont i).comp T.cont).continuousAt (lt_mem_nhds h₁)
  have hq : ∀ᶠ y in 𝓝 z, ((F y - u y : ℝ) : Circle) = 0 := by
    filter_upwards [h₂] with y hy
    rw [AddCircle.coe_sub,he]
    exact sub_eq_zero.mpr (U.value_of_positive hc hy).symm
  have hu : Continuous u := (U.cont_localValue c i).comp T.cont
  obtain ⟨V,hV,hz,hinj⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isLocallyInjective
    (F z - u z)
  refine ⟨i,F z - u z,?_⟩
  filter_upwards [hq,(hF.sub hu).continuousAt (hV.mem_nhds hz)] with y hy hy'
  have h : F y - u y = F z - u z := hinj hy' hz (hy.trans hq.self_of_nhds.symm)
  change F y = u y + _
  linarith

variable {U T} (hT : U.Tangential T D)

include hT

theorem Tangential.smooth_real (hc : Cocycle U.graph c) (hF : Continuous F)
    (he : ∀ z, (F z : Circle) = U.map hc (T.φ z)) : ContDiff ℝ 2 F := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨i,a,hi⟩ := U.local_real T hc hF he z
  have h : ∀ j ∈ Finset.univ, ContDiff ℝ 2
      (fun y => (U.ψ j ∘ T.φ) y * (c i j : ℝ)) :=
    fun j _ => (hT.smooth j).mul contDiff_const
  exact ((ContDiff.sum h).add contDiff_const).contDiffAt.congr_of_eventuallyEq hi

theorem Tangential.differential (hc : Cocycle U.graph c) (hF : Continuous F)
    (he : ∀ z, (F z : Circle) = U.map hc (T.φ z)) (z : Plane) :
    ∃ i, ∀ v, fderiv ℝ F z v = ∑ j, (c i j : ℝ) * fderiv ℝ (U.ψ j ∘ T.φ) z v := by
  obtain ⟨i,a,hi⟩ := U.local_real T hc hF he z
  refine ⟨i,fun v => ?_⟩
  rw [hi.fderiv_eq,fderiv_add_const]
  have hj (j : Fin n) := ((hT.smooth j).differentiable (by simp)) z
  have h : ∀ j ∈ Finset.univ, DifferentiableAt ℝ
      (fun y => (U.ψ j ∘ T.φ) y * (c i j : ℝ)) z := fun j _ => (hj j).mul_const _
  change fderiv ℝ (fun y => ∑ j, (U.ψ j ∘ T.φ) y * (c i j : ℝ)) z v = _
  rw [fderiv_fun_sum h]
  simp only [fderiv_mul_const (hj _),sum_apply,smul_apply,smul_eq_mul]

theorem Tangential.wedge_bound (hc : Cocycle U.graph c) (hd : Cocycle U.graph d)
    (hF : Continuous F) (hG : Continuous G)
    (he : ∀ z, (F z : Circle) = U.map hc (T.φ z)) (he' : ∀ z, (G z : Circle) = U.map hd (T.φ z))
    {C : ℕ} (hc' : ∀ i j, (c i j).natAbs ≤ C) (hd' : ∀ i j, (d i j).natAbs ≤ C)
    (z : Plane) (hz : z ∈ square) :
    |wedge F G z| ≤ ((n:ℝ)^2 * C^2 * D) * T.density z := by
  obtain ⟨i,hi⟩ := hT.differential hc hF he z
  obtain ⟨k,hk⟩ := hT.differential hd hG he' z
  have hw : wedge F G z = ∑ j, ∑ l, ((c i j : ℝ) * d k l) *
      wedge (U.ψ j ∘ T.φ) (U.ψ l ∘ T.φ) z := by
    unfold wedge
    rw [hi,hi,hk,hk,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, ∑ _l : Fin n, ((C:ℝ)*C) * (D*T.density z) := by
      refine Finset.sum_le_sum (fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
      refine Finset.sum_le_sum (fun l _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (bound_cast hc' i j) (bound_cast hd' k l)
        (abs_nonneg _) (by positivity)) (hT.wedge_le j l z hz) (abs_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem Tangential.isotropic (hc : Cocycle U.graph c) (hd : Cocycle U.graph d)
    {C : ℕ} (hc' : ∀ i j, (c i j).natAbs ≤ C) (hd' : ∀ i j, (d i j).natAbs ≤ C)
    (hs : (n:ℝ)^2 * C^2 * D * T.area < 1) :
    cup2 (T.restriction (U.map hc)) (T.restriction (U.map hd)) = 0 := by
  obtain ⟨F,hF,he⟩ := T.lifts (U.map hc)
  obtain ⟨G,hG,he'⟩ := T.lifts (U.map hd)
  have h₁ := T.periods (hT.smooth_real hc hF he) _ he
  have h₂ := T.periods (hT.smooth_real hd hG he') _ he'
  have h := h₁.determinant_zero h₂ T.regular.integrableOn_Icc
    (hT.wedge_bound hc hd hF hG he he' hc' hd') hs
  have h' := congrArg (fun k : ℤ => (k:ZMod 2)) h
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_zero] at h'
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at h'
  exact h'


end NetPartition

end Cut

end StationaryEnds.RiemannianAppendix
