module

public import StationaryEnds.RiemannianAppendix.SpinCylinderCoordinates

/-!
# Stokes on a normalized thickened torus
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Surface FacePatch

private theorem coord_cont {f : E3 → ℝ} (hf : ∀ x ∈ cube, ContDiffAt ℝ 1 f x) (i : Fin 3) :
    ContinuousOn (fun x => fderiv ℝ f x (ev i)) cube :=
  fun x hx =>
    (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt

private theorem normal_integral {f : E3 → ℝ} (hf : ∀ x ∈ cube, ContDiffAt ℝ 1 f x) :
    (∫ x in cube, fderiv ℝ f x (ev 0)) =
      (∫ z in square, f (Stokes.join 1 z)) - ∫ z in square, f (Stokes.join 0 z) := by
  have hi {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      IntegrableOn (fun z => f (Stokes.join t z)) square := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact fun z hz => ((hf _ (join_mem_cube ht hz)).continuousAt.comp
      (Stokes.join_smooth t).continuous.continuousAt).continuousWithinAt
  rw [cube_join_integral_rev (coord_cont hf 0),
    ← integral_sub (hi (right_mem_Icc.mpr zero_le_one)) (hi (left_mem_Icc.mpr zero_le_one))]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro z hz
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => f (Stokes.join r z)) ?_ ?_
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((hf _ (join_mem_cube ht hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t (join_normal z t)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (coord_cont hf 0).comp (fun t _ => (join_normal z t).continuousAt.continuousWithinAt)
      (fun _ ht => join_mem_cube ht hz)

private theorem tangential_integral {f g : E3 → ℝ}
    (hf : ∀ x ∈ cube, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ cube, ContDiffAt ℝ 1 g x)
    (h₁ : ∀ x ∈ cube, f (x + ev 1) = f x) (h₂ : ∀ x ∈ cube, g (x + ev 2) = g x) :
    (∫ x in cube, fderiv ℝ f x (ev 1) + fderiv ℝ g x (ev 2)) = 0 := by
  have hc : ContinuousOn (fun x => fderiv ℝ f x (ev 1) + fderiv ℝ g x (ev 2)) cube :=
    (coord_cont hf 1).add (coord_cont hg 2)
  rw [cube_join_integral hc]
  have hzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (∫ z in square,
        fderiv ℝ f (Stokes.join t z) (ev 1) + fderiv ℝ g (Stokes.join t z) (ev 2)) = 0 := by
    let D (a : E3 → ℝ) (z : Plane) :=
      (fderiv ℝ a (Stokes.join t z)).comp (fderiv ℝ (Stokes.join t) z)
    have hd (a : E3 → ℝ) (ha : ∀ x ∈ cube, ContDiffAt ℝ 1 a x) (z : Plane)
        (hz : z ∈ square) : HasFDerivAt (a ∘ Stokes.join t) (D a z) z :=
      ((ha _ (join_mem_cube ht hz)).differentiableAt one_ne_zero).hasFDerivAt.comp z
        ((Stokes.join_smooth t).differentiable (by simp) z).hasFDerivAt
    have hi : IntegrableOn (fun z => D f z (1,0) + D g z (0,1)) square := by
      simp only [D,ContinuousLinearMap.comp_apply,Stokes.join_deriv,ev_join₁,ev_join₂]
      exact (hc.comp (Stokes.join_smooth t).continuous.continuousOn
        (fun _ => join_mem_cube ht)).integrableOn_compact isCompact_Icc
    have hs : Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 ⊆ square := fun _ hz =>
      ⟨⟨hz.1.1.le,hz.2.1.le⟩,hz.1.2.le,hz.2.2.le⟩
    have he := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
      (f ∘ Stokes.join t) (g ∘ Stokes.join t) (D f) (D g) (0,0) (1,1) ⟨zero_le_one,zero_le_one⟩
      (fun z hz => (hd _ hf z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd _ hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd _ hf z (hs hz)) (fun z hz => hd _ hg z (hs hz)) hi
    have h₁' : (∫ s in (0:ℝ)..1, f (Stokes.join t (1,s))) =
        ∫ s in (0:ℝ)..1, f (Stokes.join t (0,s)) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le zero_le_one]
      intro s hs
      have h := h₁ _ (join_mem_cube ht (z := (0,s)) ⟨⟨le_rfl,hs.1⟩,zero_le_one,hs.2⟩)
      rwa [show Stokes.join t (0,s) + ev 1 = Stokes.join t (1,s) by
        apply splitL.injective
        simp [Stokes.split_join,ev_split₁]] at h
    have h₂' : (∫ s in (0:ℝ)..1, g (Stokes.join t (s,1))) =
        ∫ s in (0:ℝ)..1, g (Stokes.join t (s,0)) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le zero_le_one]
      intro s hs
      have h := h₂ _ (join_mem_cube ht (z := (s,0)) ⟨⟨hs.1,le_rfl⟩,hs.2,zero_le_one⟩)
      rwa [show Stokes.join t (s,0) + ev 2 = Stokes.join t (s,1) by
        apply splitL.injective
        simp [Stokes.split_join,ev_split₂]] at h
    simpa [square,D,Stokes.join_deriv,ev_join₁,ev_join₂,h₁',h₂'] using! he
  exact (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
    rw [uIcc_of_le zero_le_one]
    exact hzero)).trans (by simp)

theorem cylinder_stokes {W : E3 → E3 → E3 → ℝ}
    (hW : ∀ x ∈ cube, ∀ u v, ContDiffAt ℝ 1 (fun y => W y u v) x)
    (h₁ : ∀ x ∈ cube, ∀ u v, W (x + ev 1) u v = W x u v)
    (h₂ : ∀ x ∈ cube, ∀ u v, W (x + ev 2) u v = W x u v) :
    (∫ x in cube,
      fderiv ℝ (fun y => W y (ev 1) (ev 2)) x (ev 0) +
      fderiv ℝ (fun y => W y (ev 2) (ev 0)) x (ev 1) +
      fderiv ℝ (fun y => W y (ev 0) (ev 1)) x (ev 2)) =
      (∫ z in square, W (Stokes.join 1 z) (ev 1) (ev 2)) -
        ∫ z in square, W (Stokes.join 0 z) (ev 1) (ev 2) := by
  have hc (i j : Fin 3) (x : E3) (hx : x ∈ cube) := hW x hx (ev i) (ev j)
  have hi (i j k : Fin 3) := (coord_cont (hc i j) k).integrableOn_compact (μ := volume) cube_compact
  simp_rw [add_assoc]
  have hp : IntegrableOn (fun x => fderiv ℝ (fun y => W y (ev 2) (ev 0)) x (ev 1) +
      fderiv ℝ (fun y => W y (ev 0) (ev 1)) x (ev 2)) cube :=
    (hi 2 0 1).add (hi 0 1 2)
  rw [integral_add (hi 1 2 0) hp,normal_integral (hc 1 2),
    tangential_integral (hc 2 0) (hc 0 1) (fun x hx => h₁ x hx _ _) (fun x hx => h₂ x hx _ _),
    add_zero]

open Degree hiding triple

def CylinderMap (F : ℝ × Plane → Quat) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ 2 F (t,z)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ z, unit (F (t,z))) ∧
  Function.Periodic F (0,1,0) ∧ Function.Periodic F (0,0,1)

variable {F : ℝ × Plane → Quat}

theorem cylinder_cont (hF : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ 2 F (t,z))
    {x : E3} (hx : (splitL x).1 ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (F ∘ splitL) x :=
  (hF _ hx _).comp x splitL.contDiff.contDiffAt

private theorem form_periodic (hF : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ 2 F (t,z))
    {v : E3} {z : Plane} (hv : splitL v = (0,z)) (hp : Function.Periodic F (0,z))
    (d : Quat) (b : ℝ → ℝ) (x : E3) (hx : x ∈ cube) (u w : E3) :
    form3 d b (F ∘ splitL) (x+v) u w = form3 d b (F ∘ splitL) x u w := by
  have hp' : Function.Periodic (F ∘ splitL) v := by
    intro y
    rw [Function.comp_apply,map_add,hv,hp]
    rfl
  have hd : (splitL (x+v)).1 ∈ Icc (0:ℝ) 1 := by
    rw [map_add,hv,Prod.fst_add,add_zero]
    exact hx.1
  unfold form3
  rw [hp',periodic_derivative hp' ((cylinder_cont hF hd).differentiableAt (by simp))]

theorem torus_cylinder_stokes
    (hF : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ 2 F (t,z))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, unit (F (t,z)))
    (h₁ : Function.Periodic F (0,1,0)) (h₂ : Function.Periodic F (0,0,1))
    {d : Quat} (hd : unit d) {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) :
    (∫ x in cube, multiplier 3 b (height3 d (F (splitL x))) * chartJac3 (F ∘ splitL) x) =
      (∫ z in square, form3 d b (F ∘ splitL) (Stokes.join 1 z) (ev 1) (ev 2)) -
        ∫ z in square, form3 d b (F ∘ splitL) (Stokes.join 0 z) (ev 1) (ev 2) := by
  refine Eq.trans ?_ (cylinder_stokes (W := form3 d b (F ∘ splitL))
    (fun x hx => form3_smooth _ hb (cylinder_cont hF hx.1))
    (form_periodic hF ev_split₁ h₁ d b) (form_periodic hF ev_split₂ h₂ d b))
  have hf : ∀ᵐ x : E3, x ∉ frontier cube := by
    simpa [ae_iff] using cube_frontier
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cube_compact.measurableSet,ae_restrict_of_ae hf] with x hx hi
  have hm : cube ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp <| by
    by_contra hn
    exact hi ⟨subset_closure hx,hn⟩
  have h : ∀ᶠ y in 𝓝 x, unit ((F ∘ splitL) y) :=
    Eventually.mono hm fun _ hy => hu _ hy.1 _
  exact (form3_derivative hd hb (cylinder_cont hF hx.1) h (ev 0) (ev 1) (ev 2)).symm

end StationaryEnds.RiemannianAppendix.Cut.Spin
