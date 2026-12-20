module

public import StationaryEnds.Completion.ComparisonCalibration

/-!
# Intrinsic coordinates from three squared distances

The derivative at the origin of the tangent logarithm is the identity.
This allows the auxiliary points to be chosen arbitrarily close to the
point being charted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff

set_option maxSynthPendingDepth 7

variable {g : Point → Form} {V : Pair → VProfile} {x y z : Point} {U : Set Point}

def initialLog (V : Pair → VProfile) (x y : Point) := speed V (x,y) 0

theorem Model.log_zero (h : Model g U x V) : initialLog V x x = 0 := by
  simp [initialLog,speed,clipped,h.diagonal.self_of_nhds]

theorem Model.log_c1 (h : Model g U x V) :
    ContDiffAt ℝ 1 (initialLog V x) x :=
  (h.geodesics.self_of_nhds.smooth_velocity 0).comp x (f := fun y => (x,y))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem Model.log_deriv (h : Model g U x V) :
    HasFDerivAt (initialLog V x) (ContinuousLinearMap.id ℝ Point) x := by
  let L := (atTime (projIcc 0 1 zero_le_one 0)).comp
    (((ContinuousLinearMap.snd ℝ Point VProfile).comp datum).comp
      (ContinuousLinearMap.inr ℝ Point Point))
  have he : L = ContinuousLinearMap.id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    change v - 0 = v
    exact sub_zero _
  rw [← he]
  exact (atTime (projIcc 0 1 zero_le_one 0)).hasFDerivAt.comp x (h.linear.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) x x).prodMk (hasFDerivAt_id x)))

theorem Model.log_hit (h : Model g U x V) {P : Point → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) (v : Point) :
    ∃ y, P y ∧ ∃ r : ℝ, 0 < r ∧ initialLog V x y = r • v := by
  let L := ContinuousLinearEquiv.refl ℝ Point
  have hd : HasFDerivAt (initialLog V x) (L : Point →L[ℝ] Point) x := h.log_deriv
  have hs := h.log_c1.hasStrictFDerivAt hd (by simp)
  let e := hs.toOpenPartialHomeomorph (initialLog V x)
  have hu : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hz : e x = 0 := h.log_zero
  have hv : (0:Point) ∈ e.target := hz ▸ e.map_source hu
  have he : e.symm 0 = x := by rw [←hz,e.left_inv hu]
  have ht : Tendsto e.symm (𝓝 (0:Point)) (𝓝 x) := by
    simpa only [he] using (e.symm.continuousAt hv).tendsto
  have hr : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((continuous_id.smul (continuous_const (y:=v))).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)).tendsto
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := ((hr.eventually (ht.eventually hp)).and
    ((hr.eventually (e.open_target.mem_nhds hv)).and self_mem_nhdsWithin)).exists
  exact ⟨_,hr₁,r,hr₃,e.right_inv hr₂⟩

theorem first_action (h : ∀ᶠ p in 𝓝 (x,y), Segment g V p) :
    HasFDerivAt (fun z => action g V (z,y))
      ((-2:ℝ) • g x (initialLog V x y)) x := by
  have hh := (action_deriv h).comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const y x))
  refine hh.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change boundary g V (x,y) (v,0) = -2 * g x (initialLog V x y) v
  rw [boundary_apply]
  simp [initialLog]

def probes (g : Point → Form) (V : Pair → VProfile) (b : Fin 3 → Point) (x : Point) : Point :=
  fun i => action g V (x,b i)

theorem probes_c2 {b : Fin 3 → Point}
    (h : ∀ i, ∀ᶠ p in 𝓝 (x,b i), Segment g V p) :
    ContDiffAt ℝ 2 (probes g V b) x :=
  contDiffAt_pi.mpr fun i => (action_c2 (h i)).comp x
    (f := fun z => (z,b i)) (contDiffAt_id.prodMk contDiffAt_const)

theorem Model.coordinates (h : Model g U x V) {P : Point → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ b : Fin 3 → Point, (∀ i, P (b i)) ∧ ContDiffAt ℝ 2 (probes g V b) x ∧
      Function.Injective (fderiv ℝ (probes g V b) x) := by
  have hi := h.regular.self_of_nhds.invertible
  have hg : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 (x,y), Segment g V p :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h.geodesics.eventually_nhds
  let E := fun i : Fin 3 => (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ)
  choose b hb r hr he using fun i => h.log_hit (hp.and hg) ((g x).inverse (E i))
  have hs := probes_c2 (fun i => (hb i).2)
  refine ⟨b,fun i => (hb i).1,hs,?_⟩
  have hd (i) (v : Point) : fderiv ℝ (probes g V b) x v i = -2 * (r i * v i) := by
    have he' := (E i).hasFDerivAt.comp x (hs.differentiableAt (by norm_num)).hasFDerivAt
    have h₁ : fderiv ℝ (probes g V b) x v i = -2 * g x (initialLog V x (b i)) v :=
      DFunLike.congr_fun (he'.unique (first_action (hb i).2)) v
    have hu : g x ((g x).inverse (E i)) = E i := (hi.inverse_apply_eq.mp rfl).symm
    rw [h₁,he,map_smul,hu,smul_apply,smul_eq_mul]
    rfl
  intro u v heq
  funext i
  have hu := congrFun heq i
  rw [hd,hd] at hu
  exact mul_left_cancel₀ (hr i).ne' (mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) hu)

end StationaryEnds.Comparison.LocalDistance
