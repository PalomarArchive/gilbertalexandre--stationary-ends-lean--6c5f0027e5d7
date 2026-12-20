module

public import StationaryEnds.RiemannianAppendix.CalibrationRetraction
public import StationaryEnds.RiemannianAppendix.RadialKernel

/-!
# Lifted increments on radial disks

Use continuous lifting for the whole family of radial geodesics.
The real increment is bounded by the optimal slope times the
retraction distortion and the intrinsic geodesic length.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {δ D M : ℝ}
    {U : LengthDomain Φ S 1}

def disk (S : Set X) (o : X) (δ : ℝ) (g : E3 → Bil3) (Φ : E3 ≃ₜ X) : Set (E3 × E3) :=
  {z | ∃ p ∈ S, dist (Φ z.1) p + normAt g z < δ*dist p o}

namespace Extension

variable (A : Extension U o δ D)

theorem continuous (hD : 0 ≤ D) (hp : p ∈ S) {x : X} (hx : dist x p < δ*dist p o) :
    ContinuousAt A.get x := by
  have hl : LipschitzOnWith D.toNNReal A.get (closedBall p (δ*dist p o)) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa [Real.coe_toNNReal _ hD] using A.lip p hp)
  exact hl.continuousOn.continuousAt (closedBall_mem_nhds_of_mem hx)

end Extension

variable (P : Endpoint C)

def radial (P : Endpoint C) (Φ : E3 ≃ₜ X) (t : ℝ) (z : E3 × E3) :=
  Φ (P.point (z.1,t • z.2))

@[simp]
theorem radial_zero (z : E3 × E3) : radial P Φ 0 z = Φ z.1 := by
  rw [radial,zero_smul]
  exact congrArg Φ (P.exp_zero z.1 (.id ℝ E3))

@[simp]
theorem radial_one (z : E3 × E3) : radial P Φ 1 z = Φ (P.point z) := by
  rw [radial,one_smul]

theorem radial_continuous : Continuous (Function.uncurry (radial P Φ)) :=
  Φ.continuous.comp (P.smooth.continuous.comp
    ((continuous_snd.fst).prodMk (continuous_fst.smul continuous_snd.snd)))

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)

include h in
theorem radial_speed (z : E3 × E3) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (radial P Φ s z) (radial P Φ t z) ≤ normAt g z * dist s t := by
  wlog hst : t ≤ s generalizing s t
  · rw [dist_comm,dist_comm s t]
    exact this _ ht _ hs (le_of_not_ge hst)
  obtain ⟨q,u,hg,hq,hu,_⟩ := P.segment z.1 z.2
  rw [radial,radial,P.radial hg hq hu hs,P.radial hg hq hu ht,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hst)]
  have hm : Icc t s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht.1 hs.2
  have h' := C.geodesic_of_spray (fun r hr => hg.spray_curve r (hm hr))
  have he : EqOn (fun r => normAt g (q r,u r)) (fun _ => normAt g z) (uIcc t s) := by
    rw [uIcc_of_le hst]
    intro r hr
    have hv := hg.speed (hm hr) (left_mem_Icc.mpr zero_le_one)
    rw [hq,hu] at hv
    exact congrArg Real.sqrt hv
  have H : dist (Φ (q s)) (Φ (q t)) ≤ ∫ r in t..s, normAt g (q r,u r) :=
    h.segment_length hst h'.admissible
  rwa [intervalIntegral.integral_congr he,intervalIntegral.integral_const,
    smul_eq_mul,mul_comm] at H

/-- Increment data include the chosen branch on each geodesic. -/
structure Increment (P : Endpoint C) (Φ : E3 ≃ₜ X) (S : Set X) (o : X)
    (δ M : ℝ) (f : E3 → Circle) where
  w : E3 × E3 → ℝ
  cont : ContinuousOn w (disk S o δ g Φ)
  base : ∀ p ∈ S, ∀ x, dist (Φ x) p < δ*dist p o → ContinuousAt f x
  total : ∀ z ∈ disk S o δ g Φ, (w z : Circle) = f (P.point z) - f z.1
  cost : ∀ z ∈ disk S o δ g Φ, |w z| ≤ M * normAt g z

include h in
theorem radial_near (z : E3 × E3) (hp : dist (Φ z.1) p + normAt g z < δ*dist p o)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (radial P Φ t z) p < δ*dist p o := by
  have he := radial_speed P h z t ht 0 (left_mem_Icc.mpr zero_le_one)
  rw [radial_zero,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at he
  have hu := mul_le_of_le_one_right (show 0 ≤ normAt g z from Real.sqrt_nonneg _) ht.2
  linarith [dist_triangle (radial P Φ t z) (Φ z.1) p]

include h in
theorem increments (A : Extension U o δ D) (hD : 0 ≤ D) (F : C(U.Point,Circle))
    (ht : Tight F M) :
    Nonempty (Increment P Φ S o δ (M*D) (fun x => F (A.get (Φ x)))) := by
  let q := fun t z => A.get (radial P Φ t z)
  have hc : ContinuousOn (Function.uncurry q) (Icc 0 1 ×ˢ disk S o δ g Φ) := by
    rintro ⟨t,z⟩ ⟨ht,⟨p,hp,he⟩⟩
    exact ((A.continuous hD hp (radial_near P h z he t ht)).comp
      (f := Function.uncurry (radial P Φ)) (radial_continuous P (Φ := Φ)).continuousAt).continuousWithinAt
  obtain ⟨w,hw,hv⟩ := lift_family hc F
  refine ⟨w,hw,?_,?_,?_⟩
  · intro p hp x hx
    exact F.continuous.continuousAt.comp
      ((A.continuous hD hp hx).comp Φ.continuous.continuousAt)
  · intro z hz
    obtain ⟨u,hu,he⟩ := hv z hz
    rw [← he, AddCircle.coe_sub,hu.coe 1 (right_mem_Icc.mpr zero_le_one),
      hu.coe 0 (left_mem_Icc.mpr zero_le_one)]
    simp only [q,radial_zero,radial_one]
  · intro z hz
    obtain ⟨u,hu,he⟩ := hv z hz
    obtain ⟨p,hp,hz'⟩ := hz
    have hc' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
      mem_closedBall.mpr (radial_near P h z hz' t ht).le
    have H : Arc F (D*normAt g z) (fun t => q t z) u :=
      ⟨mul_nonneg hD (Real.sqrt_nonneg _),fun s hs t ht => by
        rw [mul_assoc]
        exact (A.lip p hp _ (hc' s hs) _ (hc' t ht)).trans
          (mul_le_mul_of_nonneg_left (radial_speed P h z s hs t ht) hD),hu⟩
    rw [← he,mul_assoc]
    exact ht H.way

end StationaryEnds.RiemannianAppendix.Cut.Calibration
