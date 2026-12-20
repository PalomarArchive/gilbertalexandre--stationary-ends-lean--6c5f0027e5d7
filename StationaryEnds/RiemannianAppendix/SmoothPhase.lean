module

public import StationaryEnds.RiemannianAppendix.CompactStokes

/-!
# Differentials of smooth circle maps

Real determinations differ locally by a constant. Therefore their
first derivatives are canonical, closed, and compatible with
restriction to every smooth parametrization.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes

def seam : Circle := ((1 / 2 : ℝ) : Circle)

theorem seam_ne : seam ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  have he : (k:ℝ) = 1/2 := by simpa using hk
  rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with h|h
  · linarith [show (k:ℝ) ≤ 0 by exact_mod_cast h]
  linarith [show (1:ℝ) ≤ k by exact_mod_cast h]

def angle (t : Circle) := (AddCircle.equivIco (1:ℝ) (1/2) t).val

theorem angle_coe (t : Circle) : (angle t : Circle) = t := AddCircle.coe_equivIco

theorem angle_cont {t : Circle} (h : t ≠ seam) : ContinuousAt angle t :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco _ _ h)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def SmoothAt (θ : E → Circle) (x : E) : Prop :=
  ∃ f : E → ℝ, ContDiffAt ℝ 2 f x ∧ ∀ᶠ y in 𝓝 x, (f y:Circle) = θ y

def differential (θ : E → Circle) : Form E :=
  fun x => fderiv ℝ (fun y => angle (θ y - θ x)) x

variable {θ ψ : E → Circle} {x : E}

theorem SmoothAt.continuousAt (h : SmoothAt θ x) : ContinuousAt θ x := by
  obtain ⟨f,hf,he⟩ := h
  exact ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hf.continuousAt).congr
    (show (fun y => (f y:Circle)) =ᶠ[𝓝 x] θ from he)

theorem SmoothAt.congr (h : SmoothAt θ x) (he : θ =ᶠ[𝓝 x] ψ) : SmoothAt ψ x := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨f,hf,hf'.and he |>.mono fun _ h' => h'.1.trans h'.2⟩

theorem SmoothAt.comp {u : F → E} {y : F} (h : SmoothAt θ (u y)) (hu : ContDiffAt ℝ 2 u y) :
    SmoothAt (θ ∘ u) y := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f ∘ u,hf.comp _ hu,hu.continuousAt.eventually he⟩

theorem SmoothAt.sub (h : SmoothAt θ x) (k : SmoothAt ψ x) : SmoothAt (θ - ψ) x := by
  obtain ⟨f,hf,hf'⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  refine ⟨f - g,hf.sub hg,?_⟩
  filter_upwards [hf',hg'] with y he he'
  rw [Pi.sub_apply,Pi.sub_apply,AddCircle.coe_sub,he,he']

theorem SmoothAt.add (h : SmoothAt θ x) (k : SmoothAt ψ x) : SmoothAt (θ + ψ) x := by
  obtain ⟨f,hf,hf'⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  refine ⟨f + g,hf.add hg,?_⟩
  filter_upwards [hf',hg'] with y he he'
  rw [Pi.add_apply,Pi.add_apply,AddCircle.coe_add,he,he']

theorem smooth_const (c : Circle) (x : E) : SmoothAt (fun _ => c) x :=
  ⟨fun _ => angle c,contDiffAt_const,Eventually.of_forall fun _ => angle_coe _⟩

omit [NormedSpace ℝ E] in
theorem difference {f g : E → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, (f y:Circle) = (g y:Circle)) :
    f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
  obtain ⟨V,hV,hx,hinj⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isLocallyInjective
    (f x - g x)
  filter_upwards [he,(hf.sub hg) (hV.mem_nhds hx)] with y hy hy'
  have ht : f y - g y = f x - g x := hinj hy' hx (by
    change ((f y - g y:ℝ):Circle) = ((f x - g x:ℝ):Circle)
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hy,he.self_of_nhds,sub_self,sub_self])
  linarith

theorem SmoothAt.lift {f : E → ℝ} (h : SmoothAt θ x) (hf : ContinuousAt f x)
    (he : ∀ᶠ y in 𝓝 x, (f y:Circle) = θ y) : ContDiffAt ℝ 2 f x := by
  obtain ⟨g,hg,hg'⟩ := h
  have ht := difference hf hg.continuousAt (he.and hg' |>.mono fun _ h' => h'.1.trans h'.2.symm)
  exact (hg.add contDiffAt_const).congr_of_eventuallyEq ht

theorem SmoothAt.smooth_angle (h : SmoothAt θ x) (he : θ x ≠ seam) :
    ContDiffAt ℝ 2 (angle ∘ θ) x :=
  h.lift ((angle_cont he).comp h.continuousAt) (Eventually.of_forall fun _ => angle_coe _)

theorem differential_eq {f : E → ℝ} (hf : ContinuousAt f x)
    (he : ∀ᶠ y in 𝓝 x, (f y:Circle) = θ y) : differential θ x = fderiv ℝ f x := by
  let u := fun y => angle (θ y - θ x)
  have hθ : ContinuousAt θ x :=
    ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hf).congr
      (show (fun y => (f y:Circle)) =ᶠ[𝓝 x] θ from he)
  have hu : ContinuousAt u x := (angle_cont (show θ x - θ x ≠ seam by
    rw [sub_self]; exact seam_ne.symm)).comp (f := fun y => θ y - θ x) (hθ.sub continuousAt_const)
  have he' : ∀ᶠ y in 𝓝 x, (u y:Circle) = ((f y - f x:ℝ):Circle) := by
    filter_upwards [he] with y hy
    rw [AddCircle.coe_sub,hy,he.self_of_nhds]
    exact angle_coe _
  have h := difference hu (hf.sub continuousAt_const) he'
  change fderiv ℝ u x = _
  rw [h.fderiv_eq,fderiv_add_const]
  exact fderiv_sub_const (f := f) (f x)

theorem differential_local {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ᶠ y in 𝓝 x, (f y:Circle) = θ y) :
    differential θ =ᶠ[𝓝 x] fderiv ℝ f := by
  filter_upwards [hf.eventually (by simp), eventually_eventually_nhds.mpr he] with y hy hy'
  exact differential_eq hy.continuousAt hy'

theorem SmoothAt.closedAt (h : SmoothAt θ x) : ClosedAt (differential θ) x := by
  obtain ⟨f,hf,he⟩ := h
  have hh := differential_local hf he
  refine ⟨(hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).congr_of_eventuallyEq hh,?_⟩
  intro v w
  rw [hh.fderiv_eq]
  exact (hf.isSymmSndFDerivAt (by simp)).eq v w

theorem SmoothAt.pullback {u : F → E} {y : F} (h : SmoothAt θ (u y)) (hu : ContDiffAt ℝ 2 u y)
    {g : F → ℝ} (hg : ContinuousAt g y)
    (he : ∀ᶠ z in 𝓝 y, (g z:Circle) = θ (u z)) :
    fderiv ℝ g y = (differential θ (u y)).comp (fderiv ℝ u y) := by
  obtain ⟨f,hf,he'⟩ := h
  have ha : ∀ᶠ z in 𝓝 y, ((f ∘ u) z:Circle) = (θ ∘ u) z := hu.continuousAt.eventually he'
  rw [← differential_eq hg (θ := θ ∘ u) he,differential_eq (hf.continuousAt.comp hu.continuousAt) ha,
    differential_eq hf.continuousAt he']
  exact fderiv_comp _ (hf.differentiableAt (by simp)) (hu.differentiableAt (by simp))

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
