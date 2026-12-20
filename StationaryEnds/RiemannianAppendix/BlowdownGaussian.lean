module

public import StationaryEnds.RiemannianAppendix.BlowdownIntrinsic

/-!
# Local radial coordinates and the equality case of distance

Smooth Gaussian coordinates on a limiting polar patch give the
radial component exactly. Positive definiteness controls the other two
coordinates, which therefore cannot change along a curve realizing
the difference in radius.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def transverse (v : E3) := split.symm (0,(split v).2)

lemma norm_transverse (v : E3) : ‖transverse v‖ ^ 2 = ‖(split v).2‖ ^ 2 := by
  rw [split_norm]
  simp [transverse]

def stretch (t c : ℝ) : E3 →L[ℝ] E3 :=
  split.symm.toContinuousLinearMap.comp
    (((t • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ Plane)).comp
      split.toContinuousLinearMap)

lemma stretch_norm (t c : ℝ) (v : E3) :
    ‖stretch t c v‖ ^ 2 = (t * (split v).1)^2 + c^2 * ‖(split v).2‖^2 := by
  rw [split_norm]
  have he : stretch t c v = split.symm (t * (split v).1,c • (split v).2) := rfl
  rw [he,split.apply_symm_apply]
  simp [norm_smul,mul_pow]

lemma stretch_radial {t c : ℝ} (hc : 0 < c) {u w : E3}
    (h : ‖stretch t c (w-u)‖ ≤ |t * (1 + (split w).1) - t * (1 + (split u).1)|) :
    (split u).2 = (split w).2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [stretch_norm,sq_abs,map_sub,Prod.fst_sub,Prod.snd_sub] at hh
  by_contra he
  have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))) 2
  nlinarith [mul_pos (pow_pos hc 2) hp]

lemma compact_transfer {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C]
    {K : Set A} {f : A → B} {g : B → C} (hk : IsCompact K)
    (hf : ContinuousOn f K) (h : ContinuousOn (g ∘ f) K) :
    ContinuousOn g (f '' K) := by
  intro z _ V hV
  let E := K ∩ (g ∘ f) ⁻¹' (interior V)ᶜ
  have he : IsCompact E := hk.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed hk.isClosed isOpen_interior.isClosed_compl) inter_subset_left
  have hc := (he.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  have hz : z ∈ (f '' E)ᶜ := by
    rintro ⟨u,hu,rfl⟩
    exact hu.2 (mem_interior_iff_mem_nhds.mpr hV)
  change g ⁻¹' V ∈ 𝓝[f '' K] z
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hc.isOpen_compl.mem_nhds hz),
    eventually_mem_nhdsWithin] with w hw h'
  obtain ⟨u,hu,rfl⟩ := h'
  by_contra hbad
  exact hw ⟨u,⟨hu,fun h₁ => hbad (show g (f u) ∈ V from interior_subset h₁)⟩,rfl⟩

lemma tube_neighborhood {Y : Type*} [MetricSpace Y] {y : Y} {t d : ℝ}
    (ht : 0 < t) (hd : 0 < d) : tube t y d ∈ 𝓝 (t,y) := by
  have h₁ : Continuous (fun z : ℝ × Y => |z.1 / t - 1|) := by fun_prop
  have h₂ : Continuous (fun z : ℝ × Y => dist z.2 y) := by fun_prop
  have h₃ : |t / t - 1| < d := by simpa [div_self ht.ne'] using hd
  filter_upwards [(h₁.tendsto (t,y)).eventually (gt_mem_nhds h₃),
    (h₂.tendsto (t,y)).eventually (gt_mem_nhds (show dist y y < d by simpa using hd))] with
      z hz hz'
  exact ⟨hz.le,hz'.le⟩

lemma MetricChart.smaller {g : E3 → Bil3} {F : E3 → E3} {S R c d : ℝ}
    (h : MetricChart g S F R c) (hd : 0 < d) (hR : d ≤ R) : MetricChart g S F d c := by
  have hs : ball (0:E3) (2*d) ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
  exact ⟨hd,h.scale,h.coefficient,h.inj.mono hs,
    fun x hx => h.maps x (hs hx),fun x hx => h.bound x (hs hx)⟩

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {Φ : E3 ≃ₜ X}
  {g : E3 → Bil3} {U : ℕ → ℝ × Y → E3} {S : ℕ → ℝ}
  {D : RadialJacobi} {t : ℝ} {y : Y}

/-- Local smooth convergence in radial coordinates, with Gauss' lemma
on the limit and no prior distance or volume comparisons for pairs
of points in a cylinder. -/
structure RadialDisk (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (t : ℝ) (y : Y) where
  e : Plane → Y
  origin : e 0 = y
  normal : ∀ᶠ d in 𝓝[>] (0:ℝ), e '' closedBall 0 d = closedBall y d
  H : E3 → Bil3
  param : Parametrization g S (fun n => U n ∘ normalMap t e) H
  cont : Continuous e
  pos : ∀ v, v ≠ 0 → 0 < H 0 v v
  gauss : ∀ x ∈ param.K, ∀ v, H x v v =
    (t * (split v).1)^2 + H x (transverse v) (transverse v)
  radius : TendstoUniformlyOn
    (fun n u => dist (Φ (U n (normalMap t e u))) o / S n)
    (fun u => (normalMap t e u).1) atTop param.K

namespace RadialDisk

variable (A : RadialDisk Φ o g S U t y)

lemma map_cont : Continuous (normalMap t A.e) := by
  have he := A.cont
  unfold normalMap
  fun_prop

lemma compact_neighborhood (ht : 0 < t) {d : ℝ} (hd : 0 < d) :
    (t,y) ∈ interior (normalMap t A.e '' closedBall 0 d) := by
  obtain ⟨p,hp,h₁,h₂⟩ := (A.normal.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hd))))).exists
  have h₀ : 0 < p := h₁
  have hs : slab p ⊆ closedBall 0 d := by
    intro u hu
    rw [mem_closedBall,dist_zero_right]
    linarith [slab_le h₀.le hu]
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (tube_neighborhood ht h₀) (by
    rw [← normalMap_image ht hp]
    exact image_mono hs)

variable [MeasurableSpace X] {μ : Measure X}

include A in
theorem neighborhood (h : Physical μ Φ g) (hg : UnitSegments Φ g) (ht : 0 < t)
    (hS : Tendsto S atTop atTop) : Nonempty (Germ o S (fun n => Φ ∘ U n) (t,y)) := by
  obtain ⟨R,c,B,hK,hb⟩ := A.param.bounds h.smooth hS A.pos
  have hl : ∀ x ∈ closedBall (0:E3) R, ∀ v, ‖stretch t c v‖^2 ≤ A.H x v v := by
    intro x hx v
    rw [stretch_norm,A.gauss x (hK hx)]
    apply add_le_add_right
    simpa only [norm_transverse] using hb.lower _ hx (transverse v)
  obtain ⟨d,hd,hd',W,hw,hw'⟩ := hb.intrinsic h hg (stretch t c) hl
  let L := normalMap t A.e
  let K := closedBall (0:E3) d
  let V := L '' K
  let r := Function.invFunOn L K
  have hr : ∀ z ∈ V, r z ∈ K ∧ L (r z) = z := fun _ hz => Function.invFunOn_pos hz
  have hk : K ⊆ A.param.K := (closedBall_subset_closedBall hd'.le).trans hK
  have hL : Continuous L := A.map_cont
  have hc : IsCompact K := isCompact_closedBall _ _
  refine ⟨⟨V,hc.image hL,A.compact_neighborhood ht hd,c*d,mul_pos hb.coefficient hd,?_,?_,
    fun z => W (r z.1,r z.2),?_,?_,?_⟩⟩
  · filter_upwards [hb.chart] with n hn
    have hh := (hn.smaller hd hd'.le).covers hg
    have he : L 0 = (t,y) := by rw [show L = normalMap t A.e from rfl,normalMap_zero,A.origin]
    change ball (Φ (U n (L 0))) (c*d*S n) ⊆ (Φ ∘ U n ∘ L) '' ball 0 d at hh
    rw [he,← Function.comp_assoc,Set.image_comp] at hh
    exact hh.trans (image_mono (image_mono ball_subset_closedBall))
  · filter_upwards [A.param.maps] with n hn
    apply compact_transfer hc hL.continuousOn
    intro u hu
    exact (Φ.continuous.continuousAt.comp (hn u (hk hu)).continuousAt).continuousWithinAt
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp A.radius ε he] with n hn
    intro z hz
    have hh := hn (r z) (hk (hr z hz).1)
    change dist (L (r z)).1 (dist (Φ (U n (L (r z)))) o / S n) < ε at hh
    rw [(hr z hz).2] at hh
    exact hh
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw ε he] with n hn
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hh := hn (r z,r w) ⟨(hr z hz).1,(hr w hw).1⟩
    change dist (W (r z,r w))
      (dist (Φ (U n (L (r z)))) (Φ (U n (L (r w)))) / S n) < ε at hh
    rw [(hr z hz).2,(hr w hw).2] at hh
    exact hh
  · intro z hz w hw he
    have he' := (hw' _ (hr z hz).1 _ (hr w hw).1).trans_eq he
    have hh : (split (r z)).2 = (split (r w)).2 := by
      apply stretch_radial (t := t) hb.coefficient
      change ‖stretch t c (r w - r z)‖ ≤ |(L (r w)).1 - (L (r z)).1|
      rwa [(hr z hz).2,(hr w hw).2]
    have h₁ : (L (r z)).2 = (L (r w)).2 := congrArg A.e hh
    rwa [(hr z hz).2,(hr w hw).2] at h₁

end RadialDisk

/-- A radial disk whose normalized transverse area is identified. -/
structure Gaussian (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (D : RadialJacobi) (t : ℝ) (y : Y)
    extends LocalPolar g S U D t y where
  cont : Continuous e
  pos : ∀ v, v ≠ 0 → 0 < H 0 v v
  gauss : ∀ x ∈ param.K, ∀ v, H x v v =
    (t * (split v).1)^2 + H x (transverse v) (transverse v)
  radius : TendstoUniformlyOn
    (fun n u => dist (Φ (U n (normalMap t e u))) o / S n)
    (fun u => (normalMap t e u).1) atTop param.K

namespace Gaussian

variable (A : Gaussian Φ o g S U D t y)

def disk : RadialDisk Φ o g S U t y :=
  ⟨A.e,A.origin,A.normal,A.H,A.param,A.cont,A.pos,A.gauss,A.radius⟩

lemma map_cont : Continuous (normalMap t A.e) := A.disk.map_cont

lemma compact_neighborhood (ht : 0 < t) {d : ℝ} (hd : 0 < d) :
    (t,y) ∈ interior (normalMap t A.e '' closedBall 0 d) := A.disk.compact_neighborhood ht hd

variable [MeasurableSpace X] {μ : Measure X}

include A in
theorem neighborhood (h : Physical μ Φ g) (hg : UnitSegments Φ g) (ht : 0 < t)
    (hS : Tendsto S atTop atTop) : Nonempty (Germ o S (fun n => Φ ∘ U n) (t,y)) :=
  A.disk.neighborhood h hg ht hS

end Gaussian

variable [MeasurableSpace X] {μ : Measure X} {p : ℕ → E3}

def Pointed.NormalCoordinates (P : Pointed Φ o g S p) :=
  ∀ t ∈ band, ∀ y : P.link, Nonempty (Gaussian Φ o g S P.transfer.U (P.M.D y) t y)

theorem Pointed.NormalCoordinates.measured {P : Pointed Φ o g S p}
    (hP : P.NormalCoordinates) (h : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) : P.MeasuredLimit μ where
  neighborhoods t ht y := (hP t ht y).elim fun A => A.neighborhood h hg (band_pos ht) hS
  volumes t ht y := (hP t ht y).elim fun A => A.growth (band_pos ht) h hS

end StationaryEnds.RiemannianAppendix.Blowdown
