module

public import StationaryEnds.RiemannianAppendix.BlowdownExtension

/-!
# Distance and radius convergence in each disk

Uniform convergence also applies to moving points, for example
to paired points on contracting normal geodesics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

def radius (i : Fin D.m) (x : E3) := P.s (D.f i x)

def sep (i : Fin D.m) (x y : E3) := dist (D.f i x) (D.f i y)

lemma continuous_radius (i : Fin D.m) : ContinuousOn (D.radius i) (closedBall 0 8) :=
  P.continuous.comp_continuousOn (D.continuous i)

lemma radius_le_sep (hS : Tendsto S atTop atTop) (i : Fin D.m) (x y : E3) :
    |D.radius i x - D.radius i y| ≤ D.sep i x y := by
  simpa only [radius,sep,Real.dist_eq,NNReal.coe_one,one_mul] using
    (P.radial_lipschitz hS).dist_le_mul (D.f i x) (D.f i y)

lemma interior_band (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {x : E3} (hx : x ∈ closedBall 0 8) : D.radius i x ∈ interiorBand := by
  have h := (D.radius_le_sep hS i x 0).trans
    (D.upper i x hx 0 (mem_closedBall_self (by norm_num)))
  have hu := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx)
    (by linarith [D.pos] : 0 ≤ 2 * D.a)
  have hv : D.radius i 0 = P.s (D.z i) := congrArg P.s (D.center i)
  obtain ⟨ha,hb⟩ := D.adjacent i
  rw [hv] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.trans hu)
  constructor <;> linarith [D.small]

lemma uniform_radius (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    TendstoUniformlyOn (fun n y => dist (Φ (D.F n i y)) o / S n) (D.radius i)
      atTop (closedBall 0 8) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [D.close _ (half_pos hε),P.radial _ (half_pos hε),
    hS.eventually (eventually_gt_atTop 0)] with n ha hb hs y hy
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ (dist (P.l n (D.f i y)) o / S n) _)
  apply lt_of_lt_of_eq _ (add_halves ε)
  apply add_lt_add
  · rw [← sub_div,abs_div,abs_of_pos hs]
    exact (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hs.le).trans_lt (ha i y hy)
  · exact hb _

lemma uniform_distance (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    TendstoUniformlyOn (fun n (y : E3 × E3) => dist (Φ (D.F n i y.1)) (Φ (D.F n i y.2)) / S n)
      (fun y => D.sep i y.1 y.2) atTop ((closedBall 0 8) ×ˢ closedBall 0 8) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [D.close _ (half_pos (half_pos hε)),P.distortion _ (half_pos hε),
    hS.eventually (eventually_gt_atTop 0)] with n ha hb hs y hy
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ (dist (P.l n (D.f i y.1)) (P.l n (D.f i y.2)) / S n) _)
  apply lt_of_lt_of_eq _ (add_halves ε)
  refine add_lt_add ?_ (hb _ _)
  rw [← sub_div,abs_div,abs_of_pos hs]
  have h (u v a b : X) : |dist u v - dist a b| ≤ dist u a + dist v b := by
    exact abs_le.mpr ⟨by linarith [dist_triangle4_left u v a b],
      by linarith [dist_triangle4_right u v a b]⟩
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (h _ _ _ _) hs.le)
  rw [add_div]
  exact (add_lt_add (ha i _ hy.1) (ha i _ hy.2)).trans_eq (add_halves _)

lemma distance_tendsto (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {x y : E3} (hx : x ∈ closedBall 0 8) (hy : y ∈ closedBall 0 8) :
    Tendsto (fun n => dist (Φ (D.F n i x)) (Φ (D.F n i y)) / S n) atTop (𝓝 (D.sep i x y)) :=
  (D.uniform_distance hS i).tendsto_at (x := (x,y)) ⟨hx,hy⟩

variable {ι : Type*} {l : Filter ι} {σ : ι → ℕ} {u v : ι → E3} {x y : E3}

lemma radius_limit (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hσ : Tendsto σ l atTop) (hx : x ∈ closedBall 0 8)
    (hu : Tendsto u l (𝓝[closedBall 0 8] x)) :
    Tendsto (fun k => dist (Φ (D.F (σ k) i (u k))) o / S (σ k)) l (𝓝 (D.radius i x)) := by
  have hh : TendstoUniformlyOn (fun k y => dist (Φ (D.F (σ k) i y)) o / S (σ k))
      (D.radius i) l (closedBall 0 8) :=
    fun V hV => hσ.eventually (D.uniform_radius hS i V hV)
  exact hh.tendsto_comp (D.continuous_radius i x hx) hu

lemma distance_limit (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hσ : Tendsto σ l atTop) (hx : x ∈ closedBall 0 8) (hy : y ∈ closedBall 0 8)
    (hu : Tendsto u l (𝓝[closedBall 0 8] x)) (hv : Tendsto v l (𝓝[closedBall 0 8] y)) :
    Tendsto (fun k => dist (Φ (D.F (σ k) i (u k))) (Φ (D.F (σ k) i (v k))) / S (σ k)) l
      (𝓝 (D.sep i x y)) := by
  have hh : TendstoUniformlyOn
      (fun k (y : E3 × E3) => dist (Φ (D.F (σ k) i y.1)) (Φ (D.F (σ k) i y.2)) / S (σ k))
      (fun y => D.sep i y.1 y.2) l ((closedBall 0 8) ×ˢ closedBall 0 8) :=
    fun V hV => hσ.eventually (D.uniform_distance hS i V hV)
  apply hh.tendsto_comp (x := (x,y)) (g := fun k => (u k,v k))
  · rw [ContinuousWithinAt,nhdsWithin_prod_eq]
    exact ((D.continuous i x hx).tendsto.comp tendsto_fst).dist
      ((D.continuous i y hy).tendsto.comp tendsto_snd)
  rw [nhdsWithin_prod_eq]
  exact hu.prodMk hv

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
