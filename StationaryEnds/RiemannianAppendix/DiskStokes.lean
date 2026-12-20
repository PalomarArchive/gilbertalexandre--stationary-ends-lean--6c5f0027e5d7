module

public import StationaryEnds.RiemannianAppendix.SurfaceSign
public import StationaryEnds.RiemannianAppendix.CompactStokes

/-!
# Stokes for a form supported in one graph

The support condition is imposed only along the cut. The pulled
back form vanishes near each edge point of the closed disk. Its
zero extension is a continuously differentiable compactly supported
form on the entire coordinate plane.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff

namespace Cut.Disk

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (Y : Disk Φ P) (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

def supported (W : Stokes.Form E3) : Prop :=
  ∀ x ∈ FaceAtlas.face Φ P, x ∈ tsupport W → x ∈ Y.B '' interior Y.K

def pull (W : Stokes.Form E3) (v : Plane) : Plane → ℝ :=
  Y.K.indicator fun z => W (Y.B z) (fderiv ℝ Y.B z v)

theorem pull_compact (W : Stokes.Form E3) (v : Plane) : HasCompactSupport (Y.pull W v) := by
  refine HasCompactSupport.of_support_subset_isCompact Y.compact ?_
  exact support_indicator_subset

variable {W : Stokes.Form E3} {z : Plane}

theorem pull_outside (hz : z ∉ Y.K) (v : Plane) : Y.pull W v =ᶠ[𝓝 z] 0 := by
  filter_upwards [Y.compact.isClosed.isOpen_compl.mem_nhds hz] with y hy
  exact indicator_of_notMem hy _

variable (hs : Y.supported W) (hw : ∀ p ∈ FaceAtlas.face Φ P, ContDiffAt ℝ 1 W p)

include hs

theorem pull_near (hz : z ∈ Y.K) (v : Plane) :
    Y.pull W v =ᶠ[𝓝 z] fun y => W (Y.B y) (fderiv ℝ Y.B y v) := by
  by_cases h : z ∈ interior Y.K
  · filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
    exact indicator_of_mem hy _
  have hz' : Y.B z ∉ tsupport W :=
    fun hm => Y.frontier_excludes hz h (hs _ (Y.in_face hz) hm)
  filter_upwards [(Y.toFacePatch.smooth hz).continuousAt.tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hz')] with y hy
  by_cases hy' : y ∈ Y.K
  · exact indicator_of_mem hy' _
  rw [pull,indicator_of_notMem hy',hy]
  rfl

include hw

theorem pull_smooth (v : Plane) : ContDiff ℝ 1 (Y.pull W v) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro z
  by_cases hz : z ∈ Y.K
  · have ha := (hw _ (Y.in_face hz)).comp z (Y.toFacePatch.smooth hz)
    have hd := ((Y.twice _ hz).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
      (contDiffAt_const (c := v))
    exact (ha.clm_apply hd).congr_of_eventuallyEq (Y.pull_near hs hz v)
  exact contDiffAt_const.congr_of_eventuallyEq (Y.pull_outside hz v)


theorem pull_deriv (hz : z ∈ Y.K) (u v : Plane) :
    fderiv ℝ (Y.pull W v) z u =
      fderiv ℝ W (Y.B z) (fderiv ℝ Y.B z u) (fderiv ℝ Y.B z v) +
      W (Y.B z) (fderiv ℝ (fderiv ℝ Y.B) z u v) := by
  have hB := ((Y.toFacePatch.smooth hz).differentiableAt one_ne_zero).hasFDerivAt
  have hW := ((hw _ (Y.in_face hz)).differentiableAt one_ne_zero).hasFDerivAt.comp z hB
  have hd := (((Y.twice _ hz).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have he := hW.clm_apply (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z))
  rw [(Y.pull_near hs hz v).fderiv_eq]
  change fderiv ℝ (fun x => (W ∘ Y.B) x (fderiv ℝ Y.B x v)) z u = _
  rw [he.fderiv]
  simp [add_comm]


theorem integral_deriv (u v : Plane) :
    (∫ z in Y.K, fderiv ℝ (Y.pull W v) z u) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact Stokes.scalar volume (Y.pull_smooth hs hw v) (Y.pull_compact W v) u
  intro z hz
  rw [(Y.pull_outside hz v).fderiv_eq]
  simp

theorem local_stokes (u v : Plane) :
    (∫ z in Y.K, fderiv ℝ W (Y.B z) (fderiv ℝ Y.B z u) (fderiv ℝ Y.B z v) -
      fderiv ℝ W (Y.B z) (fderiv ℝ Y.B z v) (fderiv ℝ Y.B z u)) = 0 := by
  have hi (a b : Plane) : IntegrableOn (fun z => fderiv ℝ (Y.pull W b) z a) Y.K :=
    (Stokes.integrable_deriv volume (Y.pull_smooth hs hw b) (Y.pull_compact W b) a).integrableOn
  calc
    _ = ∫ z in Y.K, fderiv ℝ (Y.pull W v) z u - fderiv ℝ (Y.pull W u) z v := by
      refine setIntegral_congr_fun Y.compact.measurableSet ?_
      intro z hz
      dsimp only
      rw [Y.pull_deriv hs hw hz,Y.pull_deriv hs hw hz,
        (Y.twice z hz).isSymmSndFDerivAt (by norm_num) u v]
      ring
    _ = 0 := by rw [integral_sub (hi u v) (hi v u),Y.integral_deriv hs hw,
      Y.integral_deriv hs hw,sub_zero]


variable [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X]

include B

theorem stokes :
    (∫ x : FaceAtlas.face Φ P, curl (normal (T.pull Φ)) W x.val ∂A.euclidean) = 0 := by
  have hc : ContinuousOn (curl (normal (T.pull Φ)) W) (FaceAtlas.face Φ P) := by
    intro x hx
    obtain ⟨hf,hne,_⟩ := FaceAtlas.defining B hx
    exact (curl_continuous (normal_smooth hf hne).continuousAt (hw x hx)).continuousWithinAt
  have hzero : ∀ x ∈ FaceAtlas.face Φ P, x ∉ Y.params.support →
      curl (normal (T.pull Φ)) W x = 0 := by
    intro x hx he
    have hn : x ∉ tsupport W := fun hm => he (image_mono interior_subset (hs x hx hm))
    rw [curl,(notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq]
    simp
  obtain ⟨e,he⟩ := Y.orientation B
  have hh := congrArg ((e:ℝ) * ·) (Y.local_stokes hs hw (1,0) (0,1))
  rw [← integral_const_mul,mul_zero] at hh
  rw [Y.integral_signed A B hc hzero]
  refine Eq.trans (setIntegral_congr_fun Y.compact.measurableSet ?_) hh
  intro z hz
  dsimp only
  rw [he z hz,curl_tangent W (Y.unit B hz) (Y.tangent B hz (1,0)) (Y.tangent B hz (0,1)),
    mul_assoc]
  rfl

end Cut.Disk

end StationaryEnds.RiemannianAppendix
