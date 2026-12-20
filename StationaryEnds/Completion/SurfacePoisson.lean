module

public import StationaryEnds.Completion.SurfaceSupport
public import StationaryEnds.Completion.SurfaceResolvent

/-!
# Poisson solvability on compact connected embedded surfaces

The normalized residual is a locally positive Markov transition.
Resolving a zero-mean right hand side gives a continuous density. The
integral equation promotes it to C¹, and the single-layer construction
gives a C² solution. The residual argument applies to both Euclidean
and intrinsic metric chords.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S}

theorem kernel_measurable (G : Bounded S N C) :
    Measurable (fun p : S × S => kernel N C start p.1 p.2) := by
  have hu : Continuous (fun p : S × S => N p.1) :=
    (continuous_iff_continuousAt.mpr
      (show ∀ x : S, ContinuousAt (fun y : S => N y) x from fun x =>
        (G.smooth x.property).continuousAt.comp (x := x) continuousAt_subtype_val)).comp
      continuous_fst
  have hH : Continuous (fun p : S × S => H N p.1) :=
    (continuous_iff_continuousAt.mpr
      (show ∀ x : S, ContinuousAt (fun y : S => H N y) x from fun x =>
        (G.H_smooth x.property).continuousAt.comp (x := x) continuousAt_subtype_val)).comp
      continuous_fst
  have hc : Continuous (fun p : S × S => chord p.1 p.2) := by unfold chord; fun_prop
  have hh : Continuous (fun p : S × S => height N p.1 p.2) :=
    hu.inner (by fun_prop)
  let V := adjust (coefficient C)
  have hd : Continuous (fun p : S × S => deriv V (chord p.1 p.2)) :=
    (deriv_smooth (adjust_smooth _)).continuous.comp hc
  have he : Continuous (fun p : S × S => deriv (deriv V) (chord p.1 p.2)) :=
    (deriv_smooth (deriv_smooth (adjust_smooth _))).continuous.comp hc
  change Measurable (fun p : S × S => defect N V start p.1 p.2)
  unfold defect
  have h1 := hH.measurable
  have h2 := hc.measurable
  have h3 := hh.measurable
  have h4 := hd.measurable
  have h5 := he.measurable
  fun_prop

/-- A bounded nonnegative residual with a common positive lower
bound in a neighborhood of the diagonal. -/
structure PositiveKernel (S : Set E3) (N : E3 → E3) where
  K : Family
  tame : Tame S N K
  swap : Tame S N (fun t x y => K t y x)
  measurable : Measurable (fun p : S × S => K start p.1 p.2)
  nonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K start x y
  minor : ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r → c ≤ K start x y

namespace PositiveKernel

variable (P : PositiveKernel S N)

def column (σ : Measure S) := layer σ (fun t x y => P.K t y x) 1
def action (σ : Measure S) (h : Density S) := layer σ P.K h

theorem column_eq (σ : Measure S) (t : Time) (x : E3) :
    P.column σ t x = ∫ y : S, P.K t y x ∂σ := by
  simp [column,layer]

theorem continuous (W : Balanced S N σ) (G : Bounded S N C) :
    Continuous (fun x : S => P.column σ start x) :=
  layer_continuous P.swap W G 1

theorem positive (W : Balanced S N σ) (G : Bounded S N C) (x : S) :
    0 < P.column σ start x := by
  have hi : Integrable (fun y : S => P.K start y x) σ := by
    simpa using Weight.integrable W G (P.swap.mild G) 1 start x.property
  have := W.open_positive G
  rw [column_eq,integral_pos_iff_support_of_nonneg (f := fun y : S => P.K start y x)
    (fun y => P.nonneg _ y.property _ x.property) hi]
  obtain ⟨r,hr,c,hc,h⟩ := P.minor
  apply Measure.measure_pos_of_mem_nhds σ (x := x)
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact (hc.trans_le (h _ y.property _ x.property
    (by simpa [mem_ball,Subtype.dist_eq,dist_eq_norm] using hy))).ne'

theorem lower (W : Balanced S N σ) (G : Bounded S N C) :
    ∃ m > (0:ℝ), ∀ x : S, m ≤ P.column σ start x := by
  have := isCompact_iff_compactSpace.mp G.compact
  have := isConnected_iff_connectedSpace.mp G.connected
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (P.continuous W G).continuousOn
  exact ⟨_,P.positive W G x,fun y => h (mem_univ y)⟩

def ratio (W : Balanced S N σ) (G : Bounded S N C) (h : Density S) : Density S :=
  ⟨fun x => h x / P.column σ start x,h.continuous.div (P.continuous W G)
    (fun x => (P.positive W G x).ne')⟩

def transition (W : Balanced S N σ) (G : Bounded S N C) : Transition σ where
  k x y := P.K start x y / P.column σ start y
  measurable := P.measurable.div ((P.continuous W G).comp continuous_snd).measurable
  nonneg x y := div_nonneg (P.nonneg _ x.property _ y.property) (P.positive W G y).le
  bound := by
    obtain ⟨A,hA,h⟩ := P.tame.size
    obtain ⟨m,hm,h'⟩ := P.lower W G
    refine ⟨A/m,by positivity,?_⟩
    intro x y
    exact div_le_div₀ hA.le ((le_abs_self _).trans (h _ start.property _ x.property _ y.property))
      hm (h' y)
  minor := by
    have := isCompact_iff_compactSpace.mp G.compact
    have := isConnected_iff_connectedSpace.mp G.connected
    obtain ⟨r,hr,c,hc,h⟩ := P.minor
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (P.continuous W G).continuousOn
    refine ⟨r,hr,c/P.column σ start z,div_pos hc (P.positive W G z),?_⟩
    intro x y hxy
    have hd : ‖x.val-y.val‖ < r := by simpa [Subtype.dist_eq,dist_eq_norm] using hxy
    have hh : c ≤ P.K start x y := h _ x.property _ y.property hd
    exact div_le_div₀ (le_trans hc.le hh) hh (P.positive W G y) (hz (mem_univ y))
  normalized y := by
    rw [integral_div,← P.column_eq]
    exact div_self (P.positive W G y).ne'
  forward h := by
    have he : (fun x : S => ∫ y : S, P.K start x y / P.column σ start y * h y ∂σ) =
        fun x : S => layer σ (P.K) (P.ratio W G h) start x := by
      ext x
      unfold layer
      apply integral_congr_ae
      filter_upwards with y
      simp [ratio,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    rw [he]
    exact layer_continuous P.tame W G _
  adjoint h := by
    have he : (fun y : S => ∫ x : S, P.K start x y / P.column σ start y * h x ∂σ) =
        fun y : S => layer σ (fun t a b => P.K t b a) h start y / P.column σ start y := by
      ext y
      simp only [layer,div_mul_eq_mul_div,integral_div]
    rw [he]
    exact (layer_continuous P.swap W G h).div
      (P.continuous W G) (fun x => (P.positive W G x).ne')

theorem integral_equation (W : Balanced S N σ) (G : Bounded S N C) {F : Density S}
    (hf : (∫ x, F x ∂σ) = 0) :
    ∃ h : Density S, ∀ x : S, h x * P.column σ start x - P.action σ h start x = F x := by
  have := isCompact_iff_compactSpace.mp G.compact
  have := isConnected_iff_connectedSpace.mp G.connected
  have := W.finite
  have := W.open_positive G
  obtain ⟨g,hg⟩ := (P.transition W G).solve hf
  refine ⟨P.ratio W G g,fun x => ?_⟩
  have he : (P.transition W G).run g x = P.action σ (P.ratio W G g) start x := by
    rw [Transition.run_apply,action,layer]
    apply integral_congr_ae
    filter_upwards with y
    simp [transition,ratio,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [← he]
  have hh : P.ratio W G g x * P.column σ start x = g x :=
    div_mul_cancel₀ _ (P.positive W G x).ne'
  rw [hh]
  exact DFunLike.congr_fun hg x

theorem smooth_equation (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    {F : E3 → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 1 F x) (hz : (∫ x : S, F x ∂σ) = 0) :
    ∃ b : Weight S, ∀ x : S,
      b.w x * P.column σ start x - P.action σ b.base start x = F x := by
  let w : Weight S := ⟨F,hf⟩
  obtain ⟨h,hh⟩ := P.integral_equation W G (F := w.base) hz
  let M := pull T σ (fun t x y => P.K t y x) 1 start
  let L := pull T σ (P.K) h start
  have he (x : S) : M x = P.column σ start x := by
    simp only [M,pull,Function.comp_apply,T.retract x x.property,column]
  have he' (x : S) : L x = P.action σ h start x := by
    simp only [L,pull,Function.comp_apply,T.retract x x.property,action]
  have hn (x) (hx : x ∈ S) : M x ≠ 0 :=
    (he ⟨x,hx⟩).trans_ne (P.positive W G _).ne'
  let b : Weight S := ⟨fun x => (F x + L x) / M x, fun x hx =>
    ((hf x hx).add ((P.tame.mild G).pull_smooth W G start
      (T.mem G.toEmbedded hx) h)).div ((P.swap.mild G).pull_smooth W G start
        (T.mem G.toEmbedded hx) 1) (hn x hx)⟩
  have hb : b.base = h := by
    ext x
    change (w.base x + L x) / M x = h x
    rw [he,he',div_eq_iff (P.positive W G x).ne',← hh]
    ring
  refine ⟨b,fun x => ?_⟩
  change b.base x * P.column σ start x - P.action σ b.base start x = w.base x
  rw [hb]
  exact hh x

end PositiveKernel

def euclideanKernel (G : Bounded S N C) : PositiveKernel S N where
  K := kernel N C
  tame := kernel_tame G
  swap := kernel_swap_tame G
  measurable := kernel_measurable G
  nonneg _ hx _ hy := G.kernel_nonneg hx hy
  minor := by
    obtain ⟨r,hr,h⟩ := G.kernel_minor
    exact ⟨r,hr,1/2,by norm_num,h⟩

def ratio (W : Balanced S N σ) (G : Bounded S N C) := (euclideanKernel G).ratio W G

def transition (W : Balanced S N σ) (G : Bounded S N C) := (euclideanKernel G).transition W G

theorem integral_equation (W : Balanced S N σ) (G : Bounded S N C) {F : Density S}
    (hf : (∫ x, F x ∂σ) = 0) :
    ∃ h : Density S, ∀ x : S, h x * mass σ N C start x - gain σ N C h start x = F x :=
  (euclideanKernel G).integral_equation W G hf

theorem smooth_equation (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    {F : E3 → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 1 F x) (hz : (∫ x : S, F x ∂σ) = 0) :
    ∃ b : Weight S, ∀ x : S,
      b.w x * mass σ N C start x - gain σ N C b.base start x = F x :=
  (euclideanKernel G).smooth_equation W G T hf hz

theorem Embedded.poisson (G : Embedded S N) (W : Balanced S N σ) {F : E3 → ℝ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 F x) (hz : (∫ x : S, F x ∂σ) = 0) :
    ∃ u : E3 → ℝ, ∀ x ∈ S, ContDiffAt ℝ 2 u x ∧ laplace N u x = F x := by
  obtain ⟨C,H⟩ := G.bounds
  obtain ⟨T⟩ := G.tube
  obtain ⟨b,hb⟩ := smooth_equation W H T hf hz
  refine ⟨b.field T σ (adjust (coefficient C)) start,fun x hx => ?_⟩
  exact ⟨b.field_smooth W H (adjust_smooth _) start (T.mem G hx),
    (b.equation W H T ⟨x,hx⟩).trans (hb ⟨x,hx⟩)⟩

theorem Embedded.curvature_potential (G : Embedded S N) (W : Balanced S N σ)
    (hz : (∫ x : S, gauss N x ∂σ) = 0) :
    ∃ u : E3 → ℝ, ∀ x ∈ S, ContDiffAt ℝ 2 u x ∧ laplace N u x = gauss N x :=
  G.poisson W (fun _ hx => (G.gauss_smooth hx).of_le (by simp)) hz

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
