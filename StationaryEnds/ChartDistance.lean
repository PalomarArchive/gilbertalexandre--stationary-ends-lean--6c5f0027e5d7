module

public import StationaryEnds.CompletionOrbit

/-!
# Intrinsic lengths and distance in a coordinate neighbourhood

A path is a finite concatenation of C¹ arcs, with continuous velocity all the
way to the endpoints of each arc. Each length is the integral of the metric
speed, not a chart chord length. The distance to the origin is the infimum
over paths in the region. All uses of that infimum prove the path set
nonempty and bounded below.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix MeasureTheory
open scoped Interval

noncomputable section

variable {g : Point → Mat} {K : Set Point} {x y z : Point} {l : ℝ}

/-- Metric speed of a tangent in chart coordinates. -/
def speed (g : Point → Mat) (x v : Point) : ℝ := √(v ⬝ᵥ g x *ᵥ v)

/-- A C¹ arc in K with endpoints x, y. -/
structure Segment (K : Set Point) (x y : Point) where
  a : ℝ
  b : ℝ
  ab : a ≤ b
  γ : ℝ → Point
  v : ℝ → Point
  start : γ a = x
  finish : γ b = y
  maps : MapsTo γ (Icc a b) K
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t
  cont : ContinuousOn v (Icc a b)

namespace Segment

def length (p : Segment K x y) (g : Point → Mat) : ℝ :=
  ∫ t in p.a..p.b, speed g (p.γ t) (p.v t)

theorem length_nonneg (p : Segment K x y) (g : Point → Mat) : 0 ≤ p.length g :=
  intervalIntegral.integral_nonneg p.ab fun _ _ => Real.sqrt_nonneg _

theorem continuous (p : Segment K x y) : ContinuousOn p.γ (Icc p.a p.b) :=
  fun t ht => (p.deriv t ht).continuousWithinAt

theorem left_mem (p : Segment K x y) : x ∈ K := p.start ▸ p.maps (left_mem_Icc.mpr p.ab)

theorem right_mem (p : Segment K x y) : y ∈ K := p.finish ▸ p.maps (right_mem_Icc.mpr p.ab)

/-- Restrict a segment to its initial part. -/
def initial (p : Segment K x y) {t : ℝ} (ht : t ∈ Icc p.a p.b) : Segment K x (p.γ t) where
  a := p.a
  b := t
  ab := ht.1
  γ := p.γ
  v := p.v
  start := p.start
  finish := rfl
  maps := p.maps.mono_left (Icc_subset_Icc_right ht.2)
  deriv s hs := (p.deriv s (Icc_subset_Icc_right ht.2 hs)).mono (Icc_subset_Icc_right ht.2)
  cont := p.cont.mono (Icc_subset_Icc_right ht.2)

/-- Restrict a segment to its terminal part. -/
def terminal (p : Segment K x y) {t : ℝ} (ht : t ∈ Icc p.a p.b) : Segment K (p.γ t) y where
  a := t
  b := p.b
  ab := ht.2
  γ := p.γ
  v := p.v
  start := rfl
  finish := p.finish
  maps := p.maps.mono_left (Icc_subset_Icc_left ht.1)
  deriv s hs := (p.deriv s (Icc_subset_Icc_left ht.1 hs)).mono (Icc_subset_Icc_left ht.1)
  cont := p.cont.mono (Icc_subset_Icc_left ht.1)

theorem ray_deriv (x v : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

def ray (x v : Point) {t : ℝ} (ht : 0 ≤ t)
    (hm : MapsTo (fun s : ℝ => x + s • v) (Icc 0 t) K) : Segment K x (x + t • v) where
  a := 0
  b := t
  ab := ht
  γ s := x + s • v
  v _ := v
  start := by simp
  finish := rfl
  maps := hm
  deriv s _ := (ray_deriv x v s).hasDerivWithinAt
  cont := continuousOn_const

def chord (hc : Convex ℝ K) (hx : x ∈ K) (hy : y ∈ K) : Segment K x y where
  a := 0
  b := 1
  ab := zero_le_one
  γ s := x + s • (y - x)
  v _ := y - x
  start := by simp
  finish := by simp
  maps := fun _ hs => hc.add_smul_sub_mem hx hy hs
  deriv s _ := (ray_deriv x (y - x) s).hasDerivWithinAt
  cont := continuousOn_const

end Segment

/-- A piecewise C¹ path of length l. -/
inductive Reach (g : Point → Mat) (K : Set Point) : Point → Point → ℝ → Prop where
  | nil {x : Point} (hx : x ∈ K) : Reach g K x x 0
  | cons {x y z : Point} {l : ℝ} (p : Segment K x y) (q : Reach g K y z l) : Reach g K x z (p.length g + l)

theorem Reach.nonneg (h : Reach g K x y l) : 0 ≤ l := by
  induction h with
  | nil => exact le_rfl
  | cons p _ ih => exact add_nonneg (p.length_nonneg g) ih

theorem Reach.single (p : Segment K x y) : Reach g K x y (p.length g) := by
  simpa only [add_zero] using Reach.cons p (Reach.nil (g := g) p.right_mem)

def lengths (g : Point → Mat) (K : Set Point) (x : Point) : Set ℝ :=
  {l | Reach g K x 0 l}

def distance (g : Point → Mat) (K : Set Point) (x : Point) : ℝ := sInf (lengths g K x)

theorem lengths_bdd (g : Point → Mat) (K : Set Point) (x : Point) : BddBelow (lengths g K x) :=
  ⟨0, fun _ h => Reach.nonneg h⟩

theorem distance_le (h : Reach g K x 0 l) : distance g K x ≤ l := csInf_le (lengths_bdd g K x) h

/-- A convex region with a continuous metric, uniformly comparable to the chart norm. -/
structure Region (g : Point → Mat) (K : Set Point) : Prop where
  convex : Convex ℝ K
  zero : (0 : Point) ∈ K
  continuous : ∀ i j, ContinuousOn (fun x => g x i j) K
  positive : ∀ x ∈ K, ∀ v, 0 ≤ v ⬝ᵥ g x *ᵥ v
  bound : ∀ x ∈ K, ∀ v, speed g x v ≤ 6 * ‖v‖

namespace Region

theorem speed_continuous (R : Region g K) {α : Type*} [TopologicalSpace α] {A : Set α}
    {γ v : α → Point} (hγ : ContinuousOn γ A) (hv : ContinuousOn v A) (hm : MapsTo γ A K) :
    ContinuousOn (fun t => speed g (γ t) (v t)) A := by
  have hs (i : Fin 3) : ContinuousOn (fun t => v t i) A :=
    (continuous_apply i).comp_continuousOn hv
  simp only [speed, dotProduct, mulVec]
  exact (continuousOn_finsetSum _ fun i _ => (hs i).mul
    (continuousOn_finsetSum _ fun j _ => ((R.continuous i j).comp hγ hm).mul (hs j))).sqrt

theorem integrable (R : Region g K) (p : Segment K x y) :
    IntervalIntegrable (fun t => speed g (p.γ t) (p.v t)) volume p.a p.b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le p.ab]
  exact R.speed_continuous p.continuous p.cont p.maps

theorem length_split (R : Region g K) (p : Segment K x y) {t : ℝ} (ht : t ∈ Icc p.a p.b) :
    (p.initial ht).length g + (p.terminal ht).length g = p.length g :=
  intervalIntegral.integral_add_adjacent_intervals (R.integrable (p.initial ht))
    (R.integrable (p.terminal ht))

theorem lengths_nonempty (R : Region g K) (hx : x ∈ K) : (lengths g K x).Nonempty :=
  ⟨_, Reach.single (Segment.chord R.convex hx R.zero)⟩

theorem nonneg (R : Region g K) (hx : x ∈ K) : 0 ≤ distance g K x :=
  le_csInf (R.lengths_nonempty hx) fun _ h => Reach.nonneg h

theorem distance_zero (R : Region g K) : distance g K 0 = 0 :=
  le_antisymm (distance_le (Reach.nil R.zero)) (R.nonneg R.zero)

theorem distance_le_segment (R : Region g K) (p : Segment K x y) :
    distance g K x ≤ p.length g + distance g K y := by
  rw [← sub_le_iff_le_add']
  exact le_csInf (R.lengths_nonempty p.right_mem) fun _ h =>
    sub_le_iff_le_add'.mpr (distance_le (Reach.cons p h))

theorem chord_le (R : Region g K) (hx : x ∈ K) (hy : y ∈ K) :
    (Segment.chord R.convex hx hy).length g ≤ 6 * ‖y - x‖ := by
  let p := Segment.chord R.convex hx hy
  have h : p.length g ≤ ∫ _ in (0 : ℝ)..1, 6 * ‖y - x‖ :=
    intervalIntegral.integral_mono_on p.ab (R.integrable p) intervalIntegrable_const
      fun t ht => R.bound _ (p.maps ht) _
  simpa using h

theorem dist_le (R : Region g K) (hx : x ∈ K) (hy : y ∈ K) :
    distance g K x - distance g K y ≤ 6 * ‖y - x‖ :=
  sub_le_iff_le_add.mpr ((R.distance_le_segment (Segment.chord R.convex hx hy)).trans
    (add_le_add_left (R.chord_le hx hy) _))

theorem distance_continuous (R : Region g K) : ContinuousOn (distance g K) K := by
  apply LipschitzOnWith.continuousOn (K := 6)
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  norm_num only [NNReal.coe_ofNat]
  constructor
  · linarith [R.dist_le hy hx]
  · rw [norm_sub_rev]; exact R.dist_le hx hy

end Region

namespace Region

/-- One-sided metric gradient control integrates along arbitrary arcs. -/
theorem segment_le (R : Region g K) (p : Segment K x y) {f : Point → ℝ}
    (hf : ∀ t ∈ Icc p.a p.b, DifferentiableAt ℝ f (p.γ t))
    (hb : ∀ t ∈ Icc p.a p.b, ∀ v, -(fderiv ℝ f (p.γ t) v) ≤ speed g (p.γ t) v) :
    f x - f y ≤ p.length g := by
  let s (t : ℝ) := speed g (p.γ t) (p.v t)
  let F (t : ℝ) := f (p.γ t) + ∫ r in p.a..t, s r
  have hs : ContinuousOn s (Icc p.a p.b) := R.speed_continuous p.continuous p.cont p.maps
  have hp : ContinuousOn (fun t => ∫ r in p.a..t, s r) (Icc p.a p.b) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' (R.integrable p)
      (left_mem_uIcc (a := p.a) (b := p.b))
    rw [uIcc_of_le p.ab] at hh
    exact hh
  have hc : ContinuousOn F (Icc p.a p.b) := by
    refine ContinuousOn.add ?_ hp
    intro t ht
    exact (hf t ht).continuousAt.comp_continuousWithinAt (p.continuous t ht)
  have hd (t : ℝ) (ht : t ∈ interior (Icc p.a p.b)) :
      HasDerivAt F (fderiv ℝ f (p.γ t) (p.v t) + s t) t := by
    have ht' := interior_subset ht
    have hm := mem_interior_iff_mem_nhds.mp ht
    have hd := (p.deriv t ht').hasDerivAt hm
    have hsm : StronglyMeasurableAtFilter s (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_interior (hs.mono interior_subset) t ht
    have hh : IntervalIntegrable s volume p.a t := R.integrable (p.initial ht')
    exact ((hf t ht').hasFDerivAt.comp_hasDerivAt t hd).add
      (intervalIntegral.integral_hasDerivAt_right hh hsm (hs.continuousAt hm))
  have hmon : MonotoneOn F (Icc p.a p.b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t ht).deriv]
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (hb t (interior_subset ht) (p.v t))
  have h := hmon (left_mem_Icc.mpr p.ab) (right_mem_Icc.mpr p.ab) p.ab
  simp only [F, p.start, p.finish, intervalIntegral.integral_same, add_zero] at h
  exact sub_le_iff_le_add'.mpr h

theorem sub_le_distance (R : Region g K) {f : Point → ℝ}
    (hf : ∀ t ∈ K, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ K, ∀ v, -(fderiv ℝ f t v) ≤ speed g t v) (hx : x ∈ K) :
    f x - f 0 ≤ distance g K x := by
  have h (z : Point) (l : ℝ) (hl : Reach g K x z l) : f x - f z ≤ l := by
    induction hl with
    | nil => simp
    | cons p _ ih =>
      have hseg := R.segment_le p (fun _ ht => hf _ (p.maps ht)) (fun _ ht => hb _ (p.maps ht))
      linarith [ih p.right_mem]
  exact le_csInf (R.lengths_nonempty hx) (fun _ hl => h _ _ hl)

/-- If a smooth function decreases strictly faster than metric speed at an interior
point then the distance minus that function strictly increases at a nearby point. -/
theorem improve (R : Region g K) {f : Point → ℝ} {v : Point} {U : Set Point}
    (hU : U ∈ 𝓝 x) (hx : x ∈ interior K) (hf : DifferentiableAt ℝ f x)
    (hv : fderiv ℝ f x v + speed g x v < 0) :
    ∃ y ∈ K, y ∈ U ∧ f y < f x ∧ distance g K x - f x < distance g K y - f y := by
  let γ (t : ℝ) := x + t • v
  let s (t : ℝ) := speed g (γ t) v
  have hγ : Continuous γ := by unfold γ; fun_prop
  have h0 : γ 0 = x := by simp [γ]
  have hmem : γ ⁻¹' interior K ∈ 𝓝 (0 : ℝ) :=
    hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h0.symm ▸ hx))
  have hs : ContinuousOn s (γ ⁻¹' interior K) :=
    R.speed_continuous hγ.continuousOn continuousOn_const (fun _ h => interior_subset h)
  have hsm : StronglyMeasurableAtFilter s (𝓝 (0 : ℝ)) volume :=
    ContinuousOn.stronglyMeasurableAtFilter (isOpen_interior.preimage hγ) hs 0
      (mem_of_mem_nhds hmem)
  have hd : HasDerivAt (fun t => f (γ t) + ∫ u in (0 : ℝ)..t, s u)
      (fderiv ℝ f x v + speed g x v) 0 := by
    have h1 : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x v) 0 := by
      have h2 : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [h0]; exact hf.hasFDerivAt
      exact h2.comp_hasDerivAt 0 (Segment.ray_deriv x v 0)
    have h3 := intervalIntegral.integral_hasDerivAt_right
      (show IntervalIntegrable s volume 0 0 by simp) hsm (hs.continuousAt hmem)
    have he : s 0 = speed g x v := by simp [s, h0]
    rw [← he]
    exact h1.add h3
  have hn := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
  have hU' : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ.continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hmem hU')
  obtain ⟨t, ht, ht', hneg⟩ := (eventually_mem_nhdsWithin.and
    ((gt_mem_nhds hr |>.filter_mono nhdsWithin_le_nhds).and hn)).exists
  have ht0 : 0 < t := ht
  have hm' : MapsTo γ (Icc 0 t) (interior K ∩ U) := by
    intro u hu
    apply hr'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt ht'
  have hm : MapsTo γ (Icc 0 t) K := fun _ hu => interior_subset (hm' hu).1
  let p := Segment.ray x v ht0.le hm
  have hlt : f (γ t) + p.length g < f x := by
    simp only [zero_add, h0, intervalIntegral.integral_same, add_zero, smul_eq_mul] at hneg
    by_contra! hh
    exact hneg.not_ge (mul_nonneg (inv_pos.mpr ht0).le (sub_nonneg.mpr hh))
  refine ⟨_, p.right_mem, (hm' (right_mem_Icc.mpr ht0.le)).2, ?_, ?_⟩
  · change f (γ t) < _
    linarith [p.length_nonneg g]
  · have hu : distance g K x ≤ p.length g + distance g K (γ t) := R.distance_le_segment p
    change _ < distance g K (γ t) - f (γ t)
    linarith


/-- A smooth subsolution in a ball can lie below the distance on its boundary
only if it also does so inside. We split a path at its first exit time. -/
theorem barrier (R : Region g K) {f : Point → ℝ} {r : ℝ} {c : Point}
    (h0 : (0 : Point) ∉ Metric.ball c r)
    (he : ∀ y ∈ K, y ∉ Metric.ball c r → f y ≤ distance g K y)
    (hf : ∀ y ∈ Metric.closedBall c r, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ Metric.closedBall c r, ∀ v, -(fderiv ℝ f y v) ≤ speed g y v) (hx : x ∈ K) :
    f x ≤ distance g K x := by
  have paths (z : Point) (l : ℝ) (h : Reach g K x z l) (hz : z = 0) : f x ≤ l := by
    induction h with
    | nil =>
      subst_vars
      exact (he _ R.zero h0).trans R.distance_zero.le
    | @cons x y z l p q ih =>
      subst z
      by_cases hxin : x ∈ Metric.ball c r
      case neg => exact (he x hx hxin).trans (distance_le (Reach.cons p q))
      by_cases hstay : MapsTo p.γ (Icc p.a p.b) (Metric.ball c r)
      · have hs := R.segment_le p
          (fun _ ht => hf _ (Metric.ball_subset_closedBall (hstay ht)))
          (fun _ ht => hb _ (Metric.ball_subset_closedBall (hstay ht)))
        linarith [ih p.right_mem rfl]
      let A := Icc p.a p.b ∩ p.γ ⁻¹' (Metric.ball c r)ᶜ
      have hn : A.Nonempty := by
        by_contra h
        exact hstay fun t ht => by
          by_contra hy
          exact h ⟨t, ht, hy⟩
      have hk : IsCompact A :=
        isCompact_Icc.of_isClosed_subset
          (p.continuous.preimage_isClosed_of_isClosed isClosed_Icc Metric.isOpen_ball.isClosed_compl)
          inter_subset_left
      obtain ⟨t, ht, hmin⟩ := hk.exists_isMinOn hn continuousOn_id
      have hs : MapsTo p.γ (Icc p.a t) (Metric.closedBall c r) := by
        intro u hu
        by_cases hut : u < t
        · apply Metric.ball_subset_closedBall
          by_contra hnot
          exact hut.not_ge (hmin ⟨Icc_subset_Icc_right ht.1.2 hu, hnot⟩)
        have hle : t = u := le_antisymm (le_of_not_gt hut) hu.2
        subst u
        rw [Metric.mem_closedBall]
        by_contra! hgt
        have hc : ContinuousOn (fun s => dist (p.γ s) c) (Icc p.a t) := by
          simp only [dist_eq_norm]
          exact ((p.continuous.mono (Icc_subset_Icc_right ht.1.2)).sub continuousOn_const).norm
        have hstart : dist (p.γ p.a) c ≤ r := by rw [p.start]; exact (Metric.mem_ball.mp hxin).le
        obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht.1.1 hc (show r ∈ Icc _ _ from
          ⟨hstart, hgt.le⟩)
        have hnot : p.γ s ∉ Metric.ball c r := fun h => (Metric.mem_ball.mp h).ne heq
        have hts : t ≤ s := hmin ⟨Icc_subset_Icc_right ht.1.2 hs, hnot⟩
        have hst := le_antisymm hs.2 hts
        subst s
        exact hgt.ne heq.symm
      have hseg := R.segment_le (p.initial ht.1)
        (fun _ hu => hf _ (hs hu)) (fun _ hu => hb _ (hs hu))
      have hrest := (he _ (p.maps ht.1) ht.2).trans
        (distance_le (Reach.cons (p.terminal ht.1) q))
      linarith [R.length_split p ht.1]
  exact le_csInf (R.lengths_nonempty hx) (fun _ hl => paths _ _ hl rfl)

end Region

end

end StationaryEnds.Eikonal
