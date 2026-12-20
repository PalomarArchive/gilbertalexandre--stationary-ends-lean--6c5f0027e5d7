module

public import StationaryEnds.RiemannianAppendix.BlowdownPointed

/-!
# Noncollapse propagates throughout the limiting cylinder

The volume test is imposed at the selected points only. Nearby centers
inherit a positive lower bound by the exterior normal comparison. On
the limiting cylinder the property is locally constant, and all angular
directions are connected by minimizing meridians to the north pole.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

theorem PolarLink.Minimizing.preconnected {Y : Type*} [MetricSpace Y] {K : Y → ℝ}
    {L : PolarLink Y K} (h : L.Minimizing) : IsPreconnected (univ : Set Y) := by
  apply isPreconnected_of_forall L.north
  intro y _
  obtain ⟨φ,hφ,t,ht,rfl⟩ := h.onto y
  refine ⟨(fun t => L.exp t φ) '' Icc 0 (L.cut φ),subset_univ _,
    ⟨0,⟨le_rfl,(L.cut_pos φ).le⟩,L.start _⟩,⟨t,ht,rfl⟩,?_⟩
  exact isPreconnected_Icc.image _ (h.exp_cont φ hφ)

lemma propagate {Z : Type*} [TopologicalSpace Z] {A : Set Z} (ha : IsPreconnected A)
    (ho : IsOpen A) {P : Z → Prop}
    (hs : ∀ z ∈ A, ∀ᶠ w in 𝓝 z, P z ↔ P w)
    {z : Z} (hz : z ∈ A) (hp : P z) (w : Z) (hw : w ∈ A) : P w := by
  let U := {x | x ∈ A ∧ P x}
  let V := {x | x ∈ A ∧ ¬ P x}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hpx⟩
    filter_upwards [ho.mem_nhds hx,hs x hx] with y hy he
    exact ⟨hy,he.mp hpx⟩
  have hv : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hpx⟩
    filter_upwards [ho.mem_nhds hx,hs x hx] with y hy he
    exact ⟨hy,mt he.mpr hpx⟩
  have hcov : A ⊆ U ∪ V := fun x hx =>
    (em (P x)).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
  by_contra h
  obtain ⟨x,_,hx,hx'⟩ := ha U V hu hv hcov ⟨z,hz,hz,hp⟩ ⟨w,hw,hw,h⟩
  exact hx'.2 hx.2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {o : X} {r₀ : ℝ}

lemma ball_comparison (hn : ExteriorNormals μ o r₀) {S : ℝ} (hS : 0 < S)
    (hr : 2 * r₀ ≤ S/100) {x y : X} (hy : S/12 ≤ dist y o)
    (hd : dist x y ≤ S/100) {δ : ℝ} (hδ : 0 < δ) :
    (min (1/2) δ)^3 * μ.real (ball x (S/20)) ≤ μ.real (ball y (δ * S)) := by
  let l := min (1/2) δ
  have hl : 0 < l := lt_min (by norm_num) hδ
  have hl' : l < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let A := ball x (S/20)
  have hdist (z : X) (hz : z ∈ A) : dist z y < S/10 := by
    linarith [mem_ball.mp hz,dist_triangle z x y]
  have hcomp (z : X) (hz : z ∈ A) :
      dist z y < dist z o + dist y o - 2 * r₀ := by
    linarith [mem_ball.mp hz,dist_triangle z x y,dist_nonneg (x := z) (y := o)]
  obtain ⟨C⟩ := hn.normal y A measurableSet_ball hcomp l ⟨hl,hl'⟩
  have him : C.shrink A ⊆ ball y (δ*S) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball,C.radial z hz,mul_zero,add_zero]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [hdist z hz.1] : dist z y < S) hl)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le)
  have h := ENNReal.toReal_mono (measure_ball_lt_top (μ := μ) (x := y) (r := δ*S)).ne
    ((C.shrink_spec hl hl'.le (Subset.refl A) measurableSet_ball).2.trans (measure_mono him))
  rw [ENNReal.toReal_ofReal_mul _ _ (by positivity)] at h
  exact h

variable {S : ℕ → ℝ} {x y : ℕ → X}

def Massive (μ : Measure X) (S : ℕ → ℝ) (x : ℕ → X) :=
  ∃ a > (0:ℝ), ∀ᶠ n in atTop, a * S n ^ 3 ≤ μ.real (ball (x n) (S n / 20))

lemma Massive.transfer (h : Massive μ S x) (hn : ExteriorNormals μ o r₀)
    (hS : Tendsto S atTop atTop)
    (hy : ∀ᶠ n in atTop, S n / 12 ≤ dist (y n) o)
    (hd : ∀ᶠ n in atTop, dist (x n) (y n) ≤ S n / 100)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, c * S n ^ 3 ≤ μ.real (ball (y n) (δ*S n)) := by
  obtain ⟨a,ha,h⟩ := h
  have hl : 0 < min (1/2) δ := lt_min (by norm_num) hδ
  refine ⟨(min (1/2) δ)^3 * a,by positivity,?_⟩
  filter_upwards [hS.eventually (eventually_gt_atTop 0),
    hS.eventually (eventually_ge_atTop (200*r₀)),h,hy,hd] with n hpos hr hx hy' hd'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
    (ball_comparison hn hpos (by linarith) hy' hd' hδ)

lemma Massive.near (h : Massive μ S x) (hn : ExteriorNormals μ o r₀)
    (hS : Tendsto S atTop atTop)
    (hy : ∀ᶠ n in atTop, S n / 12 ≤ dist (y n) o)
    (hd : ∀ᶠ n in atTop, dist (x n) (y n) ≤ S n / 100) : Massive μ S y := by
  obtain ⟨a,ha,h'⟩ := h.transfer hn hS hy hd (δ := 1/20) (by norm_num)
  refine ⟨a,ha,?_⟩
  filter_upwards [h'] with n hh
  rwa [show S n / 20 = 1/20 * S n by ring]

variable {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {p : ℕ → E3}

namespace Pointed

def location (P : Pointed Φ o g S p) (z : ℝ × P.link) (n : ℕ) := Φ (P.transfer.U n z)

def cylinder (P : Pointed Φ o g S p) := band ×ˢ (univ : Set P.link)

/-- Zeroth-order data of pointed convergence, away from the collars.
Continuity only at the single resolution `1/100` will suffice. -/
structure Coherent (P : Pointed Φ o g S p) : Prop where
  center : ∃ z ∈ P.cylinder, ∀ᶠ n in atTop, dist (Φ (p n)) (P.location z n) ≤ S n / 100
  radius : ∀ z ∈ P.cylinder, Tendsto (fun n => dist (P.location z n) o / S n) atTop (𝓝 z.1)
  local_control : ∀ z ∈ P.cylinder, ∀ᶠ w in 𝓝 z, ∀ᶠ n in atTop,
    dist (P.location z n) (P.location w n) ≤ S n / 100

variable {P : Pointed Φ o g S p}

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
lemma Coherent.location_bounds (h : P.Coherent) (hS : Tendsto S atTop atTop)
    {z : ℝ × P.link} (hz : z ∈ P.cylinder) :
    ∀ᶠ n in atTop, S n / 12 ≤ dist (P.location z n) o ∧ dist (P.location z n) o ≤ 21 * S n := by
  have hlo : 1/12 < z.1 := lt_trans (by norm_num) (show z.1 ∈ band from hz.1).1
  have hup : z.1 < 21 := lt_trans (show z.1 ∈ band from hz.1).2 (by norm_num)
  filter_upwards [hS.eventually (eventually_gt_atTop 0),
    (h.radius z hz).eventually (Ioo_mem_nhds hlo hup)] with n h0 hh
  exact ⟨by linarith [(lt_div_iff₀ h0).mp hh.1], ((div_lt_iff₀ h0).mp hh.2).le⟩

theorem Coherent.massive (h : P.Coherent) (hn : ExteriorNormals μ o r₀)
    (hS : Tendsto S atTop atTop) (hp : Massive μ S (Φ ∘ p))
    (z : ℝ × P.link) (hz : z ∈ P.cylinder) : Massive μ S (P.location z) := by
  have hlo (w : ℝ × P.link) (hw : w ∈ P.cylinder) :
      ∀ᶠ n in atTop, S n / 12 ≤ dist (P.location w n) o :=
    (h.location_bounds hS hw).mono fun _ hn => hn.1
  have ho : IsOpen P.cylinder := band_open.prod isOpen_univ
  have hc : IsPreconnected P.cylinder := isPreconnected_Ioo.prod P.minimizing.preconnected
  obtain ⟨a,ha,hpa⟩ := h.center
  refine propagate hc ho (P := fun w => Massive μ S (P.location w)) ?_ ha
    (hp.near hn hS (hlo a ha) hpa) z hz
  intro w hw
  filter_upwards [ho.mem_nhds hw,h.local_control w hw] with u hu he
  exact ⟨fun h' => h'.near hn hS (hlo u hu) he,
    fun h' => h'.near hn hS (hlo w hw) (he.mono fun n h => by rwa [dist_comm])⟩

end Pointed

end StationaryEnds.RiemannianAppendix.Blowdown
