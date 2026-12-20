module

public import StationaryEnds.Completion.ComparisonIsometry
public import StationaryEnds.NeighborhoodComparison

/-!
# Comparison of completions from intrinsic distances

The punctured maps are set-theoretic inverses identifying the spatial
infinities. Preservation of intrinsic length distance supplies all
regularity of the maps and the metric identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open LocalDistance Matrix
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 7

namespace LocalDistance

def basic (i j : Fin 3) : Form :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj j : Point →L[ℝ] ℝ)

def tensor (γ : Coefficients) (x : Point) : Form :=
  ∑ i, ∑ j, γ x i j • basic i j

theorem tensor_apply (γ : Coefficients) (x v w : Point) :
    tensor γ x v w = v ⬝ᵥ γ x *ᵥ w := by
  simp [tensor,basic,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

variable {γ γ' : Coefficients} {U T : Set Point} {x : Point} {F G : Point → Point}

theorem tensor_continuous (h : ∀ i j, ContinuousOn (fun y => γ y i j) U) :
    ContinuousOn (tensor γ) U :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (h i j).smul continuousOn_const

theorem tensor_regular (hp : (γ x).PosDef)
    (hc : ∀ i j, ContDiffAt ℝ 2 (fun y => γ y i j) x) :
    Regular (tensor γ) x := by
  refine ⟨ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hc i j).smul contDiffAt_const,?_,?_⟩
  · intro v w
    have he : (γ x)ᵀ = γ x := by simpa using hp.isHermitian.eq
    rw [tensor_apply,tensor_apply,dotProduct_mulVec,← Matrix.mulVec_transpose,he,
      dotProduct_comm]
  intro v hv
  rw [tensor_apply]
  simpa using hp.dotProduct_mulVec_pos hv

theorem tensor_pull (hf : DifferentiableAt ℝ F x)
    (h : ∀ v w, tensor γ x v w = tensor γ' (F x) (fderiv ℝ F x v) (fderiv ℝ F x w)) :
    pullMetric F γ' x = γ x := by
  ext i j
  have he (v w : Point) : v ⬝ᵥ (pullMetric F γ' x) *ᵥ w = v ⬝ᵥ γ x *ᵥ w := by
    rw [pullMetric,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v (jacMat F x)ᵀ,Matrix.vecMul_transpose,
      Eikonal.jac_action hf,Eikonal.jac_action hf]
    simpa only [tensor_apply] using (h v w).symm
  simpa using he (Pi.single i 1) (Pi.single j 1)

end LocalDistance

/-- Length distance in the stated coordinate domain, with values in the
extended nonnegative reals. -/
def intrinsic (γ : Coefficients) (U : Set Coord) (x y : Coord) : ℝ≥0∞ :=
  distance (tensor γ) U x y

/-- All maps in a punctured distance comparison are initially arbitrary
functions. The domains may be disconnected. -/
structure DistanceIsometry (γ γ' : Coefficients) (F G : Coord → Coord) : Prop where
  vertex : F 0 = 0
  inverse_vertex : G 0 = 0
  tends : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0)
  returns : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0)
  tail : ∃ U T : Set Coord, U ∈ 𝓝[≠] 0 ∧ T ∈ 𝓝[≠] 0 ∧
    (∀ x ∈ U, (γ x).PosDef) ∧ (∀ y ∈ T, (γ' y).PosDef) ∧
    (∀ i j, ContinuousOn (fun y => γ y i j) U) ∧
    (∀ i j, ContinuousOn (fun y => γ' y i j) T) ∧
    MapsTo F U T ∧ MapsTo G T U ∧ InvOn F G T U ∧
    ∀ x ∈ U, ∀ y ∈ U, intrinsic γ U x y = intrinsic γ' T (F x) (F y)

variable {q qi q' qi' : Coefficients} {Ω Ω' : Coord → ℝ} {F G : Coord → Coord}

theorem SmoothChart.regular_physical (a : SmoothChart q qi Ω) :
    ∀ᶠ x in 𝓝[≠] 0, ∀ i j, ContDiffAt ℝ 2 (fun y => physical q Ω y i j) x := by
  filter_upwards [a.metric.metricC3.eventually.filter_mono nhdsWithin_le_nhds,
    (a.regular.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds,a.punctured]
    with x hq hΩ hx
  intro i j
  exact ((hΩ.pow 2).inv (pow_ne_zero _ hx.ne')).mul
    ((hq.smooth i j).of_le (by norm_num))

private theorem local_tail {P : Coord → Prop} (h : ∀ᶠ x in 𝓝[≠] 0, P x) :
    ∀ᶠ x in 𝓝[≠] 0, ∀ᶠ y in 𝓝 x, P y := by
  filter_upwards [((eventually_nhdsWithin_iff.mp h).eventually_nhds).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hn
  filter_upwards [hx,isOpen_compl_singleton.mem_nhds hn] with y hy hn'
  exact hy hn'

/-- The preservation of distance alone supplies the maps' differentiability
and the pullback relation between metric tensors. -/
theorem DistanceIsometry.orbit
    (h : DistanceIsometry (physical q Ω) (physical q' Ω') F G)
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω') :
    OrbitIsometry (physical q Ω) (physical q' Ω') F G := by
  obtain ⟨U,T,hU,hT,hp,hp',hc,hc',hF,hG,hi,hd⟩ := h.tail
  have hu : ∀ᶠ z in 𝓝[≠] (0:Coord), z ∈ U := hU
  have ht : ∀ᶠ z in 𝓝[≠] (0:Coord), z ∈ T := hT
  have hl : G ∘ F =ᶠ[𝓝[≠] 0] id := hu.mono fun _ hx => hi.2 hx
  have hr : F ∘ G =ᶠ[𝓝[≠] 0] id := ht.mono fun _ hx => hi.1 hx
  have he : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 2 F x ∧
      pullMetric F (physical q' Ω') x = physical q Ω x := by
    filter_upwards [local_tail hu,h.tends.eventually (local_tail ht),
      local_tail a.regular_physical,h.tends.eventually (local_tail b.regular_physical),
      h.tends.eventually (punctured_local_eq hr),hl] with x hx hy hq hq' hj h₀
    obtain ⟨V,hv⟩ := model ((hx.and hq).mono fun _ e => tensor_regular (hp _ e.1) e.2)
      (tensor_continuous hc) hx
    obtain ⟨W,hw⟩ := model ((hy.and hq').mono fun _ e => tensor_regular (hp' _ e.1) e.2)
      (tensor_continuous hc') hy
    have hf : Preserves (tensor (physical q Ω)) U (tensor (physical q' Ω')) T F x := by
      filter_upwards [continuous_fst.continuousAt.eventually hx,
        continuous_snd.continuousAt.eventually hx] with p h₁ h₂
      exact hd _ h₁ _ h₂
    have hg : Preserves (tensor (physical q' Ω')) T (tensor (physical q Ω)) U G (F x) := by
      filter_upwards [continuous_fst.continuousAt.eventually hy,
        continuous_snd.continuousAt.eventually hy] with p h₁ h₂
      have heq := hd _ (hG h₁) _ (hG h₂)
      rw [hi.1 h₁,hi.1 h₂] at heq
      exact heq.symm
    obtain ⟨h₁,h₂⟩ := point_isometry hv hw hf hg h₀ hj
    exact ⟨h₁,tensor_pull (h₁.differentiableAt (by norm_num)) h₂⟩
  exact OrbitIsometry.of_C2 a b h.vertex h.inverse_vertex h.tends h.returns hl hr
    (he.mono fun _ e => e.1) (he.mono fun _ e => e.2)

/-- Lemma 12 with an isometry of the intrinsic length spaces of the
punctured ends. Neither map is assumed continuous there. -/
theorem distance_comparison
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω')
    (h : DistanceIsometry (physical q Ω) (physical q' Ω') F G) :
    ∃ κ κ', SmoothExtension q Ω q' Ω' F κ ∧ SmoothExtension q' Ω' q Ω G κ' ∧
      G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id :=
  comparison a b (h.orbit a b)

/-- When the completed metrics are smooth on full neighborhoods, so
are the maps and their logarithmic multipliers. -/
theorem distance_comparison_near
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω')
    (h : DistanceIsometry (physical q Ω) (physical q' Ω') F G)
    (hs : ∀ᶠ x in 𝓝 (0:Coord), ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hp : ∀ᶠ x in 𝓝 (0:Coord), (q x).PosDef)
    (hs' : ∀ᶠ x in 𝓝 (0:Coord), ∀ i j, ContDiffAt ℝ ∞ (fun y => q' y i j) x)
    (hp' : ∀ᶠ x in 𝓝 (0:Coord), (q' x).PosDef) :
    ∃ κ κ', SmoothExtension q Ω q' Ω' F κ ∧ SmoothExtension q' Ω' q Ω G κ' ∧
      G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id ∧
      ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ κ x ∧
        ContDiffAt ℝ ∞ G x ∧ ContDiffAt ℝ ∞ κ' x := by
  obtain ⟨κ,κ',u,v,l,r⟩ := distance_comparison a b h
  refine ⟨κ,κ',u,v,l,r,?_⟩
  filter_upwards [u.near hs hp hs' hp',v.near hs' hp' hs hp] with x hu hv
  exact ⟨hu.1,hu.2,hv⟩

/-- The metric is evaluated on a curve via its coordinate matrix. -/
theorem intrinsic_formula (γ : Coefficients) (U : Set Coord) (x y : Coord) :
    intrinsic γ U x y = ⨅ (u : ℝ → Coord) (_ : Arc U x y u),
      ENNReal.ofReal (∫ t in (0:ℝ)..1,
        √(deriv u t ⬝ᵥ γ (u t) *ᵥ deriv u t)) := by
  simp only [intrinsic,distance,length,density,tensor_apply]

end StationaryEnds.Comparison
