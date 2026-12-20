module

public import StationaryEnds.RiemannianAppendix.BlowdownAxes

/-!
# Smooth convergence on a cylinder of rays

Local bounds and zeroth-order convergence on normal disks imply
smooth convergence after developing the link. A subsequential limit
does not have to supply global metric convergence, a limiting metric
in Cartesian coordinates or any quantitative rate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] {Y : Type*} [MeasurableSpace Y]
  {M : ErnstBand Y} {L : PolarLink Y M.K}

private lemma metric_frame (θ φ : ℝ) :
    (flatMetric (sph 1 θ φ) (sph 1 θ φ) = 1 ∧
      flatMetric (sph 1 θ φ) (sphT 1 θ φ) = 0 ∧
      flatMetric (sph 1 θ φ) (sphP 1 θ φ) = 0) ∧
    (flatMetric (sphT 1 θ φ) (sphT 1 θ φ) = 1 ∧
      flatMetric (sphT 1 θ φ) (sphP 1 θ φ) = 0 ∧
      flatMetric (sphP 1 θ φ) (sphP 1 θ φ) = sin θ ^ 2) := by
  have h₁ := norm_frame θ φ 1 0 0
  have h₂ := norm_frame θ φ 0 1 0
  have h₃ := norm_frame θ φ 0 0 1
  have h₁₂ := norm_frame θ φ 1 1 0
  have h₁₃ := norm_frame θ φ 1 0 1
  have h₂₃ := norm_frame θ φ 0 1 1
  simp only [frame,zero_smul,one_smul,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,zero_mul,one_mul,norm_add_sq_real] at h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  simp only [flatMetric_apply,real_inner_self_eq_norm_sq]
  refine ⟨⟨h₁,?_,?_⟩,⟨h₂,?_,h₃⟩⟩ <;> linarith

theorem Developed.flat (hK : ∀ y, M.K y = 1) (hq : ∀ y, (M.D y).Quadratic) :
    Developed M L (fun _ => flatMetric) where
  continuous := continuousOn_const
  symm _ _ v w := by rw [flatMetric_apply,flatMetric_apply,real_inner_comm w v]
  radial φ _ θ _ _ _ := (metric_frame θ φ).1
  link φ _ θ hθ := by
    rw [L.sine hK hθ.1.le hθ.2]
    exact (metric_frame θ φ).2
  variation := by
    intro φ _ θ _ b c t ht
    let a := ‖angular θ φ b c 1‖
    refine ⟨t*a,0,?_,?_⟩
    · dsimp only
      rw [flatMetric_apply,real_inner_self_eq_norm_sq,angular_scale θ φ b c t,
        norm_smul_of_nonneg (band_pos ht).le]
      simp [a]
    have he : (fun u => flatMetric (angular θ φ b c u) (angular θ φ b c u)) =
        (fun u : ℝ => (u*a)^2) := by
      funext u
      rw [flatMetric_apply,real_inner_self_eq_norm_sq,angular_scale θ φ b c u,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
    rw [he]
    have h0 := band_pos ht
    convert ((hasDerivAt_id' t).mul_const a).pow 2 using 1
    obtain ⟨ha,hc,hb,_⟩ := (hq (L.exp θ φ)).shape ht
    simp [ha,hc,hb]
    field_simp

/-- Smooth precompactness in local normal disks, with the relative radial
coordinate as the first parameter. A smooth change of charts is required
only in the case where the link has curvature one. -/
structure SmoothLimit (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ) (p : ℕ → E3) where
  link : Type
  [metric : MetricSpace link]
  [meas : MeasurableSpace link]
  M : ErnstBand link
  L : PolarLink link M.K
  equations : M.Equations
  minimizing : L.Minimizing
  arc : L.ArcLength
  U : ℕ → ℝ × link → E3
  inj : ∀ᶠ n in atTop, InjOn (U n) (radii ×ˢ (univ : Set link))
  pointed : ∀ᶠ n in atTop, p n ∈ U n '' (radii ×ˢ (univ : Set link))
  rays : ∀ y : link, Rays Φ o g S U (M.D y) y
  development : (∀ y, M.K y = 1) → ∀ x ∈ model,
    ∃ a : E3 → E3, a x = 0 ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 x, (‖z‖,L.point z) = normalMap ‖x‖ (rays (L.point x)).e (a z)

attribute [instance] SmoothLimit.metric SmoothLimit.meas

variable {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {p : ℕ → E3}

namespace SmoothLimit

variable (P : SmoothLimit Φ o g S p)

def F (n : ℕ) := forward (M := P.M) P.L (P.U n)

lemma lift {x : E3} (hx : x ∈ model) (hK : ∀ y, P.M.K y = 1) :
    ∃ a : E3 → E3, AngleLift P.L x a ∧
      (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 x, ∀ n, P.F n z =
        P.U n (normalMap ‖x‖ (P.rays (P.L.point x)).e (a z)) := by
  obtain ⟨a,h₀,ha,he⟩ := P.development hK x hx
  have hd := ha.self_of_nhds.differentiableAt (by simp)
  have hc : Tendsto (fun z => (split (a z)).2) (𝓝 x) (𝓝 0) := by
    have hh : ContinuousAt (fun z => (split (a z)).2) x :=
      (split.continuous.continuousAt.comp hd.continuousAt).snd
    simpa only [h₀,map_zero,Prod.snd_zero] using hh.tendsto
  refine ⟨a,⟨h₀,hd,he.mono fun z hz => congrArg Prod.fst hz,?_⟩,ha,
    he.mono fun z hz n => congrArg (P.U n) hz⟩
  filter_upwards [he,hc.eventually (P.rays (P.L.point x)).link_distance] with z hz hh
  exact (congrArg (fun y => dist y (P.L.point x)) (congrArg Prod.snd hz)).trans hh

lemma bounds {x : E3} (hx : x ∈ model) (hK : ∀ y, P.M.K y = 1) (hg : ContDiff ℝ ∞ g) :
    (∀ᶠ p in around x, ContDiffAt ℝ ∞ (P.F p.1) p.2) ∧
    BoundedJets (fun n => scaledPullback g (S n) (P.F n)) x := by
  obtain ⟨a,hl,ha,he⟩ := P.lift hx hK
  exact ((P.rays (P.L.point x)).bounded ‖x‖ hx).lift hg hl.zero ha he

lemma local_radius {x : E3} (hx : x ∈ model) (hK : ∀ y, P.M.K y = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in around x, |‖p.2‖ - dist (Φ (P.F p.1 p.2)) o / S p.1| ≤ ε := by
  obtain ⟨a,hl,_,ha⟩ := P.lift hx hK
  let A := P.rays (P.L.point x)
  have hd := Metric.tendstoUniformlyOn_iff.mp (A.radius ‖x‖ hx) ε he
  have hc : ∀ᶠ z in 𝓝 x, a z ∈ (A.param ‖x‖ hx).K :=
    hl.diff.continuousAt.preimage_mem_nhds (by rw [hl.zero]; exact (A.param _ hx).center)
  filter_upwards [tendsto_fst.eventually hd,tendsto_snd.eventually hc,
    tendsto_snd.eventually hl.radial,tendsto_snd.eventually ha] with p hp hz hr hu
  rw [hr,hu p.1]
  simpa only [Real.dist_eq,normalMap] using (hp _ hz).le

theorem regular [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    (hK : ∀ y, P.M.K y = 1) (hq : ∀ y, (P.M.D y).Quadratic)
    {x : E3} (hx : x ∈ regularPoints) :
    Tendsto (fun n => scaledPullback g (S n) (P.F n) x) atTop (𝓝 flatMetric) := by
  obtain ⟨t,ht,θ,hθ,φ,hφ,rfl⟩ := hx
  let z := sph t θ φ
  have hz : z ∈ model := mem_model_sph ht θ φ
  obtain ⟨a,hl,_,he⟩ := P.lift hz hK
  let A := P.rays (P.L.point z)
  have hlim := pullback_limit (F := P.F) (A.param ‖z‖ hz) hl.zero hl.diff
    (fun n => he.mono fun y hy => hy n)
  have hs (n : ℕ) (v w : E3) :
      scaledPullback g (S n) (P.F n) z v w = scaledPullback g (S n) (P.F n) z w v := by
    rw [scaledPullback_apply,scaledPullback_apply,h.symm _ _ _]
  have hv (v : E3) : A.H ‖z‖ 0 (fderiv ℝ a z v) (fderiv ℝ a z v) = ‖v‖^2 := by
    rw [A.isotropic (hq _) hz]
    have hh : ‖z‖ = t := norm_sph (band_pos ht) θ φ
    rw [hh]
    exact hl.isometric P.minimizing P.arc hK hθ hφ (band_pos ht) v
  rw [symmetric_limit hlim hs hv] at hlim
  exact hlim

end SmoothLimit

end StationaryEnds.RiemannianAppendix.Blowdown
