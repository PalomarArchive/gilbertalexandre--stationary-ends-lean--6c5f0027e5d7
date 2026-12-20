module

public import StationaryEnds.Completion.SurfaceDerivative

/-!
# Differentiation of the regularized and limiting layer integrals

The normal retraction turns projected differentials into ordinary
Fréchet derivatives. Joint continuity gives local uniform convergence of
these derivatives down to the singular endpoint.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {f : Family}
  {T : Tube S N} {t : Time} {x : E3}

def Tube.domain (T : Tube S N) : Set E3 :=
  interior {x | T.R x ∈ S ∧ ContDiffAt ℝ 2 T.R x ∧
    ∀ v, ⟪fderiv ℝ T.R x v,N (T.R x)⟫ = 0}

theorem Tube.domain_open (T : Tube S N) : IsOpen T.domain := isOpen_interior

theorem Tube.mem (T : Tube S N) (B : Embedded S N) (hx : x ∈ S) : x ∈ T.domain := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [T.near _ hx,(T.smooth _ hx).eventually (by simp),
    T.map_tangent B hx] with y hy h₁ h₂
  exact ⟨hy,h₁,h₂⟩

theorem Tube.range (hx : x ∈ T.domain) : T.R x ∈ S := (interior_subset hx).1

theorem Tube.regular (hx : x ∈ T.domain) : ContDiffAt ℝ 2 T.R x := (interior_subset hx).2.1

theorem Tube.tan (hx : x ∈ T.domain) (v : E3) :
    ⟪fderiv ℝ T.R x v,N (T.R x)⟫ = 0 := (interior_subset hx).2.2 v

def layer (σ : Measure S) (f : Family) (h : Density S) (t : Time) (x : E3) :=
  ∫ y : S, f t x y * h y ∂σ

def jac (σ : Measure S) (f : Family) (N : E3 → E3) (h : Density S)
    (t : Time) (x : E3) : E3 →L[ℝ] ℝ := ∫ y : S, h y • Surface.diff f N t x y ∂σ

def pull (T : Tube S N) (σ : Measure S) (f : Family) (h : Density S)
    (t : Time) := layer σ f h t ∘ T.R

def pullDeriv (T : Tube S N) (σ : Measure S) (f : Family) (h : Density S)
    (t : Time) (x : E3) := (jac σ f N h t (T.R x)).comp (fderiv ℝ T.R x)

theorem Regular.deriv_kernel (K : Regular S N f) (ht : 0 < t.val) (hx : x ∈ T.domain)
    (h : Density S) (y : S) :
    HasFDerivAt (fun z => f t (T.R z) y * h y)
      ((h y • Surface.diff f N t (T.R x) y).comp (fderiv ℝ T.R x)) x := by
  have hh := K.joint _ t.property _ (Tube.range hx) _ y.property
    (add_pos_of_nonneg_of_pos (chord_nn _ _) ht)
  have hd := (K.diff ⟨ht,t.property.2⟩ (Tube.range hx) y.property).hasFDerivAt
  have he := hd.comp x ((Tube.regular hx).differentiableAt (by simp)).hasFDerivAt
  apply (he.mul_const (h y)).congr_fderiv
  ext v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,diff_eq hh,project,Tube.tan hx,zero_smul,
    sub_zero]

theorem Regular.deriv_cont (K : Regular S N f) (G : Embedded S N) (ht : 0 < t.val)
    (hx : x ∈ T.domain) (h : Density S) (y : S) :
    ContinuousAt (fun p : E3 × S =>
      (h p.2 • Surface.diff f N t (T.R p.1) p.2).comp (fderiv ℝ T.R p.1)) (x,y) := by
  have hg := Tube.regular hx
  have hr := hg.continuousAt.comp (x := (x,y)) continuousAt_fst
  have hh := K.joint _ t.property _ (Tube.range hx) _ y.property
    (add_pos_of_nonneg_of_pos (chord_nn _ _) ht)
  have hu : ContinuousAt (fun p : E3 × S => (t.val,T.R p.1,p.2.val)) (x,y) :=
    continuousAt_const.prodMk (hr.prodMk
      (continuous_subtype_val.comp continuous_snd).continuousAt)
  exact (((h.continuous.comp continuous_snd).continuousAt).smul
    (((hh.continuousAt_fderiv one_ne_zero).comp (x := (x,y))
      (f := fun p : E3 × S => (t.val,T.R p.1,p.2.val)) hu).clm_comp
      ((G.tangent_cont (Tube.range hx)).comp (x := (x,y))
      (f := T.R ∘ Prod.fst) hr))).clm_comp
    ((hg.continuousAt_fderiv (by simp)).comp (x := (x,y)) continuousAt_fst)

theorem Mild.pull_positive (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (ht : 0 < t.val) (hx : x ∈ T.domain) (h : Density S) :
    HasFDerivAt (pull T σ f h t) (pullDeriv T σ f h t x) x := by
  have := W.finite
  have := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨U,hc,hU',hu⟩ := exists_compact_subset T.domain_open hx
  have hU := mem_interior_iff_mem_nhds.mp hU'
  let F := fun z (y : S) => f t (T.R z) y * h y
  let A := fun z (y : S) => (h y • Surface.diff f N t (T.R z) y).comp (fderiv ℝ T.R z)
  have hFc (z : E3) (hz : z ∈ T.domain) : Continuous (F z) :=
    (joint_positive K.toRegular ⟨ht,t.property.2⟩
      (⟨T.R z,Tube.range hz⟩ : S)).mul h.continuous
  have hAc (z : E3) (hz : z ∈ T.domain) : Continuous (A z) :=
    continuous_iff_continuousAt.mpr fun y =>
      (K.deriv_cont G.toEmbedded ht hz h y).comp (x := y)
        (f := fun y => (z,y)) (by fun_prop)
  obtain ⟨M,hM⟩ := (hc.prod (isCompact_univ (X := S))).exists_bound_of_continuousOn
    (f := Function.uncurry A) fun p hp =>
      (K.deriv_cont G.toEmbedded ht (hu hp.1) h p.2).continuousWithinAt
  have he := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := σ) (s := U) (F := F) (F' := A)
    (bound := fun _ => M) hU
    ((show ∀ᶠ z in 𝓝 x, z ∈ T.domain from T.domain_open.mem_nhds hx).mono fun z hz => (hFc z hz).aestronglyMeasurable)
    (compact_integrable G.compact (hFc x hx)) (hAc x hx).aestronglyMeasurable
    (ae_of_all _ fun y z hz => hM (z,y) ⟨hz,mem_univ _⟩) (integrable_const M)
    (ae_of_all _ fun y z hz => K.deriv_kernel ht (hu hz) h y)
  apply he.congr_fderiv
  have hk := (K.derivative_weak G.toEmbedded h).integrable W G (t,⟨T.R x,Tube.range hx⟩)
  change Integrable (fun y : S => h y • Surface.diff f N t (T.R x) y) σ at hk
  ext v
  rw [ContinuousLinearMap.integral_apply (compact_integrable G.compact (hAc x hx)),
    pullDeriv,ContinuousLinearMap.comp_apply,jac,ContinuousLinearMap.integral_apply hk]
  rfl

theorem Tube.continuous {V : Type*} [TopologicalSpace V] {f : Time → E3 → V}
    (hx : x ∈ T.domain) (t : Time)
    (hc : Continuous (fun p : Center S => f p.1 p.2)) :
    ContinuousAt (fun p : Time × E3 => f p.1 (T.R p.2)) (t,x) := by
  classical
  let Q : E3 → S := fun z => if h : T.R z ∈ S then ⟨T.R z,h⟩ else ⟨T.R x,Tube.range hx⟩
  have he : (fun z => (Q z).val) =ᶠ[𝓝 x] T.R := by
    filter_upwards [T.domain_open.mem_nhds hx] with z hz
    simp [Q,Tube.range hz]
  have hq : ContinuousAt Q x := by
    rw [ContinuousAt,tendsto_subtype_rng]
    simpa only [Function.comp_def,he.self_of_nhds] using
      (((Tube.regular hx).continuousAt.tendsto).congr' he.symm)
  have hh : ContinuousAt (fun p : Time × E3 => f p.1 (Q p.2)) (t,x) :=
    hc.continuousAt.comp (f := fun p : Time × E3 => (p.1,Q p.2))
      (continuousAt_fst.prodMk (hq.tendsto.comp (continuousAt_snd (p := (t,x))).tendsto))
  exact hh.congr (by
    filter_upwards [(continuousAt_snd (p := (t,x))).eventually he] with p hp
    exact congrArg (f p.1) hp)

theorem Mild.pull_cont (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (h : Density S) (hx : x ∈ T.domain) (t : Time) :
    ContinuousAt (Function.uncurry (pull T σ f h)) (t,x) :=
  Tube.continuous (f := layer σ f h) hx t
    ((K.scalar_weak G.toEmbedded h).continuous W G)

theorem Regular.pullDeriv_cont (K : Regular S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (h : Density S) (hx : x ∈ T.domain) (t : Time) :
    ContinuousAt (Function.uncurry (pullDeriv T σ f h)) (t,x) :=
  (Tube.continuous (f := jac σ f N h) hx t
    ((K.derivative_weak G.toEmbedded h).continuous W G)).clm_comp
    (((Tube.regular hx).continuousAt_fderiv (by simp)).comp (x := (t,x)) continuousAt_snd)

def start : Time := ⟨0,le_rfl,zero_le_one⟩

def step (n : ℕ) : Time := ⟨1/((n:ℝ)+1),by positivity,
  (div_le_one (by positivity)).mpr (by simp)⟩

theorem step_limit : Tendsto step atTop (𝓝 start) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem limit_deriv {g : Time → E3 → ℝ} {J : Time → E3 → E3 →L[ℝ] ℝ}
    {U : Set E3} (hU : IsOpen U)
    (hg : ∀ x ∈ U, ContinuousAt (Function.uncurry g) (start,x))
    (hJ : ∀ x ∈ U, ContinuousAt (Function.uncurry J) (start,x))
    (hd : ∀ t : Time, 0 < t.val → ∀ x ∈ U, HasFDerivAt (g t) (J t x) x) (hx : x ∈ U) :
    HasFDerivAt (g start) (J start x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) hU
    (f := g ∘ step) (f' := J ∘ step) ?_ (fun n => hd _ (show 0 < (step n).val by
      change 0 < 1/((n:ℝ)+1); positivity)) ?_ hx
  · rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro y hy
    have h₁ := (hJ y hy).tendsto.comp
      ((tendsto_const_nhds (x := start) (f := atTop ×ˢ 𝓝 y)).prodMk_nhds
        (tendsto_snd (f := (atTop : Filter ℕ))))
    have h₂ := (hJ y hy).tendsto.comp
      ((step_limit.comp (tendsto_fst (g := 𝓝 y))).prodMk_nhds tendsto_snd)
    exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
  · intro y hy
    exact (hg y hy).tendsto.comp (step_limit.prodMk_nhds tendsto_const_nhds)

theorem Mild.pull_deriv (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (t : Time) (hx : x ∈ T.domain) (h : Density S) :
    HasFDerivAt (pull T σ f h t) (pullDeriv T σ f h t x) x := by
  rcases t.property.1.eq_or_lt with he|hp
  · obtain rfl : t = start := Subtype.ext he.symm
    exact limit_deriv (g := pull T σ f h) (J := pullDeriv T σ f h) T.domain_open
      (fun _ hz => K.pull_cont W G h hz _) (fun _ hz => K.pullDeriv_cont W G h hz _)
      (fun _ ht _ hz => K.pull_positive W G ht hz h) hx
  exact K.pull_positive W G hp hx h

theorem Mild.pull_smooth (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (t : Time) (hx : x ∈ T.domain) (h : Density S) : ContDiffAt ℝ 1 (pull T σ f h t) x := by
  rw [contDiffAt_one_iff]
  refine ⟨pullDeriv T σ f h t,T.domain,T.domain_open.mem_nhds hx,?_,
    fun _ hz => K.pull_deriv W G t hz h⟩
  exact fun z hz => ((K.pullDeriv_cont W G h hz t).comp
    (f := fun w => (t,w)) (x := z) (by fun_prop)).continuousWithinAt

theorem Mild.jac_tangent (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (t : Time) (hx : x ∈ S) (h : Density S) (i : Fin 3) :
    D N i (pull T σ f h t) x = jac σ f N h t x (project N x (ev i)) := by
  rw [D,(K.pull_deriv W G t (T.mem G.toEmbedded hx) h).fderiv,pullDeriv,
    ContinuousLinearMap.comp_apply,T.tangent x hx _ (project_normal (G.unit hx) _),T.retract x hx]

theorem Mild.D_positive (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (ht : 0 < t.val) (hx : x ∈ S) (h : Density S) (i : Fin 3) :
    D N i (pull T σ f h t) x = ∫ y : S, h y * D N i (fun z => f t z y) x ∂σ := by
  rw [K.jac_tangent W G T t hx h i,jac]
  have hi := (K.derivative_weak G.toEmbedded h).integrable W G (t,⟨x,hx⟩)
  change Integrable (fun y : S => h y • Surface.diff f N t x y) σ at hi
  rw [ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  have he := K.joint _ t.property _ hx _ y.property
    (add_pos_of_nonneg_of_pos (chord_nn _ _) ht)
  dsimp only
  rw [smul_apply,diff_eq he]
  have hq : project N x (project N x (ev i)) = project N x (ev i) := by
    nth_rw 1 [project]
    rw [project_normal (G.unit hx),zero_smul,sub_zero]
  simp only [hq,D,smul_eq_mul]

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
