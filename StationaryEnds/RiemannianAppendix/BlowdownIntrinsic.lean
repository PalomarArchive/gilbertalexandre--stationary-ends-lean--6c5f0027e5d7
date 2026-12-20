module

public import StationaryEnds.RiemannianAppendix.BlowdownEllipticity

/-!
# Intrinsic distances from convergence of metric coefficients

On a smaller coordinate ball, metric convergence gives uniform
convergence of the intrinsic distances after rescaling. A fixed linear
lower bound on the limiting metric then holds for displacements,
including in the radial and angular directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Bounds

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {Φ : E3 ≃ₜ X} {g H : E3 → Bil3} {S : ℕ → ℝ} {F : ℕ → E3 → E3} {R c B d : ℝ}
  (A : Bounds g S F H R c B)

include A in
lemma small_radius : ∃ d > 0, d < R ∧ 2*B*d < c*(R-d) := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), 2*B*d < c*(R-d) :=
    (isOpen_lt (by fun_prop : Continuous (fun d : ℝ => 2*B*d))
      (by fun_prop : Continuous (fun d : ℝ => c*(R-d)))).mem_nhds
        (show 2*B*0 < c*(R-0) by simpa using mul_pos A.coefficient A.radius)
  obtain ⟨d,hd,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (eventually_nhdsWithin_of_eventually_nhds (h.and (gt_mem_nhds A.radius)))).exists
  exact ⟨d,hd,h₂,h₁⟩

include A in
lemma small_distances (h : Physical μ Φ g) (hd : d < R) (hs : 2*B*d < c*(R-d)) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall 0 d, ∀ w ∈ closedBall 0 d,
      distS Φ (S n) (F n) u w < c * (R - ‖u‖) ∧
      distS Φ (S n) (F n) u w ≤ 2*B*d := by
  filter_upwards [A.chart,A.upper] with n hn hb
  intro u hu w hw
  have hu' := closedBall_subset_closedBall hd.le hu
  have hw' := closedBall_subset_closedBall hd.le hw
  rw [mem_closedBall,dist_zero_right] at hu hw
  have hm : ‖w-u‖ ≤ 2*d := by linarith [norm_sub_le w u]
  have hlim := (hn.upper h A.constant hb hu' hw').trans
    (mul_le_mul_of_nonneg_left hm A.constant.le)
  rw [show B * (2*d) = 2*B*d by ring] at hlim
  exact ⟨(hlim.trans_lt hs).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) A.coefficient.le),hlim⟩

include A in
theorem distance_cauchy (h : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hd : d < R) (hd₀ : 0 < d) (hs : 2*B*d < c*(R-d)) :
    UniformCauchySeqOn (fun n z => distS Φ (S n) (F n) z.1 z.2) atTop
      (closedBall 0 d ×ˢ closedBall 0 d) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  have hB := A.constant
  let δ := ε / (4*B*d)
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ * (2*B*d) < ε := by
    unfold δ
    field_simp
    linarith
  have hu := A.compare hp
  rw [prod_atTop_atTop_eq,eventually_atTop_prod_self'] at hu
  obtain ⟨N,hN⟩ := hu
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (A.chart.and (A.small_distances h hd hs))
  refine ⟨max N M,?_⟩
  rintro n hn m hm ⟨u,w⟩ ⟨hu,hw⟩
  have h₁ : u ∈ ball (0:E3) R := closedBall_subset_ball hd hu
  have h₂ : w ∈ ball (0:E3) R := closedBall_subset_ball hd hw
  have hlt (i : ℕ) (hi : max N M ≤ i) (j : ℕ) (hj : max N M ≤ j) :
      distS Φ (S i) (F i) u w - distS Φ (S j) (F j) u w < ε := by
    obtain ⟨ci,_⟩ := hM i (le_of_max_le_right hi)
    obtain ⟨cj,hj'⟩ := hM j (le_of_max_le_right hj)
    obtain ⟨h₀,h₃⟩ := hj' u hu w hw
    have hq := cj.transfer h hg ci (show 0 < 1 + δ by positivity)
      (hN i (le_of_max_le_left hi) j (le_of_max_le_left hj)) h₁ h₂ h₀
    linarith [mul_le_mul_of_nonneg_left h₃ hp.le]
  rw [Real.dist_eq,abs_lt]
  exact ⟨neg_lt.mpr (by rw [neg_sub]; exact hlt m hm n hn),hlt n hn m hm⟩

include A in
theorem intrinsic (h : Physical μ Φ g) (hg : UnitSegments Φ g)
    (L : E3 →L[ℝ] E3) (hl : ∀ x ∈ closedBall 0 R, ∀ v, ‖L v‖^2 ≤ H x v v) :
    ∃ d > (0:ℝ), d < R ∧ ∃ D : E3 × E3 → ℝ,
      TendstoUniformlyOn (fun n z => distS Φ (S n) (F n) z.1 z.2) D atTop
        (closedBall 0 d ×ˢ closedBall 0 d) ∧
      ∀ u ∈ closedBall (0:E3) d, ∀ w ∈ closedBall (0:E3) d, ‖L (w-u)‖ ≤ D (u,w) := by
  obtain ⟨d,hd₀,hd,hs⟩ := A.small_radius
  have hc := A.distance_cauchy h hg hd hd₀ hs
  have he : ∀ z ∈ closedBall (0:E3) d ×ˢ closedBall (0:E3) d,
      ∃ a, Tendsto (fun n => distS Φ (S n) (F n) z.1 z.2) atTop (𝓝 a) :=
    fun _ hz => cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
  choose! D hD using he
  refine ⟨d,hd₀,hd,D,hc.tendstoUniformlyOn_of_tendsto hD,?_⟩
  intro u hu w hw
  have he' : Tendsto (fun δ : ℝ => (1+δ) * D (u,w)) (𝓝[>] 0) (𝓝 (D (u,w))) := by
    have hc' : Continuous (fun δ : ℝ => (1+δ) * D (u,w)) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto he'
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  apply ge_of_tendsto ((hD (u,w) ⟨hu,hw⟩).const_mul (1+δ))
  filter_upwards [A.chart,A.to_limit hδ,A.small_distances h hd hs] with n hn hlim hb
  exact hn.lower hg L (by positivity) (fun x hx v => (hl x hx v).trans (hlim x hx v))
    (closedBall_subset_ball hd hu) (closedBall_subset_ball hd hw) (hb u hu w hw).1

end Bounds

end StationaryEnds.RiemannianAppendix.Blowdown
