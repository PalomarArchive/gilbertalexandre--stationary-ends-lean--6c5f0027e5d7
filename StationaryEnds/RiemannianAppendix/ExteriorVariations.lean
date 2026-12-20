module

public import StationaryEnds.RiemannianAppendix.JacobiDensity

/-!
# Exterior comparison from minimizing geodesics

Input is a smooth geodesic exponential with its angular Jacobi equation
and the nonnegative second variation of length-minimizing segments.
The radial Ricci sign is imposed only at points exterior to the compact
core. Both a ball about an exterior center and the shifted contractions
from the original center follow, with no polar integral assumptions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped RealInnerProductSpace
open Blowdown

variable {X : Type*} [MetricSpace X] {x o : X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
  {r₀ : ℝ}

namespace RadialMap
variable (G : RadialMap x)

/-- Data of the two orthogonal geodesic variations. The first coordinate
is the radial velocity, measured in the initial orthonormal frame. -/
structure GeodesicVariations (Φ : E3 ≃ₜ X) (g : E3 → Bil3) (o : X) (r₀ : ℝ) : Prop where
  diff : Differentiable ℝ (G.coord Φ)
  injective : InjOn G.exp G.uncut
  variation : ∀ u : E3, ‖u‖ = 1 → ∀ T : ℝ, 0 < T → T • u ∈ G.short →
    ∃ (P : JacobiPair T) (U : E3 →L[ℝ] E3),
      ContinuousOn P.curvature (Ico 0 T) ∧ IndexForm.Stable P.curvature T ∧
      OrthonormalAt flatMetric U ∧ U (axes 0) = u ∧
      ∀ s ∈ Ioo 0 T,
        (r₀ < dist (G.exp (s • u)) o → 0 ≤ P.k s + P.n s) ∧
        ∃ W : E3 →L[ℝ] E3, OrthonormalAt (g (G.coord Φ (s • u))) W ∧
          (fderiv ℝ (G.coord Φ) (s • u)).comp U = W.comp (P.radial s)

theorem unit_vector {v : E3} (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ‖v‖ • ‖v‖⁻¹ • v = v := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),inv_mul_cancel₀ hv.ne',
    smul_inv_smul₀ hv.ne']
  exact ⟨rfl,rfl⟩

theorem extension {v : E3} (hv : v ∈ G.uncut) (hn : 0 < ‖v‖)
    (M : ℝ) (hm : ‖v‖ < M) :
    ∃ T : ℝ, ‖v‖ < T ∧ T ≤ M ∧ T • ‖v‖⁻¹ • v ∈ G.short := by
  obtain ⟨t,ht,h⟩ := hv
  have ht' : ‖v‖ < t*‖v‖ := lt_mul_of_one_lt_left hn ht
  let T := min M (t*‖v‖)
  have he : ‖v‖ < T := lt_min hm ht'
  refine ⟨T,he,min_le_left _ _,?_⟩
  rw [smul_smul, ← div_eq_mul_inv]
  exact G.inward (div_nonneg (hn.trans he).le hn.le)
    ((div_le_iff₀ hn).mpr (min_le_right _ _)) (zero_lt_one.trans ht) h

theorem ray_dist {u : E3} (hu : ‖u‖ = 1) {T : ℝ} (ht : 0 < T)
    (h : T • u ∈ G.short) {s : ℝ} (hs : s ∈ Icc 0 T) :
    dist (G.exp (s • u)) x = s ∧ dist (G.exp (T • u)) (G.exp (s • u)) = T - s := by
  have he : (s/T) • T • u = s • u := by rw [smul_smul,div_mul_cancel₀ _ ht.ne']
  have hh := G.partial_eq h ⟨div_nonneg hs.1 ht.le,(div_le_one ht).mpr hs.2⟩
  rw [he] at hh
  constructor
  · have heq : dist (G.exp (s • u)) x = ‖s • u‖ := hh.1
    rw [heq,norm_smul,hu,mul_one,Real.norm_of_nonneg hs.1]
  · rw [hh.2,norm_smul,hu,mul_one,Real.norm_of_nonneg ht.le,sub_mul,one_mul,
      div_mul_cancel₀ _ ht.ne']

theorem avoid {v : E3} (hv : v ∈ G.uncut) (hn : 0 < ‖v‖)
    (h : dist (G.exp v) x < dist (G.exp v) o + dist x o - 2*r₀) :
    ∃ T : ℝ, ‖v‖ < T ∧ T • ‖v‖⁻¹ • v ∈ G.short ∧
      ∀ s ∈ Ioo 0 T, r₀ < dist (G.exp (s • ‖v‖⁻¹ • v)) o := by
  let u := ‖v‖⁻¹ • v
  obtain ⟨hu,he⟩ := unit_vector hn
  have hs : dist (G.exp v) x = ‖v‖ := G.uncut_short hv
  have hyo : r₀ < dist (G.exp v) o := by
    linarith [dist_triangle x (G.exp v) o,dist_comm x (G.exp v)]
  obtain ⟨T,ht,hT,hmin⟩ := G.extension hv hn (‖v‖+dist (G.exp v) o-r₀) (by linarith)
  refine ⟨T,ht,hmin,fun s hst => ?_⟩
  have hseg : ‖v‖ • u ∈ G.short := by rw [show ‖v‖ • u = v from he]; exact G.uncut_short hv
  have hp := dist_triangle (G.exp v) (G.exp (s • u)) o
  rcases le_or_gt s ‖v‖ with hle | hlt
  · obtain ⟨h₁,h₂⟩ := G.ray_dist hu hn hseg ⟨hst.1.le,hle⟩
    rw [he] at h₂
    linarith [dist_triangle x (G.exp (s • u)) o,dist_comm x (G.exp (s • u))]
  · have hmin' := G.inward hst.1.le hst.2.le (hn.trans ht) hmin
    have h₂ := (G.ray_dist hu hst.1 hmin' ⟨hn.le,hlt.le⟩).2
    rw [he,dist_comm] at h₂
    linarith [hst.2]

end RadialMap

theorem JacobiRay.congr {f g : ℝ → ℝ} (h : JacobiRay f) {b : ℝ} (hb : 1 < b)
    (he : EqOn g f (Ioo 0 b)) : JacobiRay g := by
  obtain ⟨c,a,d,k,p,q,hc,h⟩ := h
  refine ⟨min b c,a,d,k,p,q,lt_min hb hc,fun t ht => ?_⟩
  have htb : t ∈ Ioo 0 b := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h₁,h₂,h₃⟩ := h t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  rw [he htb]
  exact ⟨h₁,h₂.congr_of_eventuallyEq (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds htb)),h₃⟩

namespace RadialMap.GeodesicVariations
variable {G : RadialMap x} (A : G.GeodesicVariations Φ g o r₀)

include A

theorem jacobi {v : E3} {r T : ℝ} (hr : 0 ≤ r) (hv : r < ‖v‖) (hT : ‖v‖ < T)
    (hmin : T • ‖v‖⁻¹ • v ∈ G.short)
    (ho : ∀ s ∈ Ioo r T, r₀ < dist (G.exp (s • ‖v‖⁻¹ • v)) o) :
    JacobiRay (G.spherical Φ g r v) := by
  have hn := hr.trans_lt hv
  obtain ⟨P,U,hp,hs,hu,_,hw⟩ := A.variation _ (unit_vector hn).1 T (hn.trans hT) hmin
  have ht {s : ℝ} (h : s ∈ Ioo r T) : s ∈ Ioo 0 T := ⟨hr.trans_lt h.1,h.2⟩
  have hj := P.ray hr hv hT (fun _ he => P.det_ne hp hs (ht he))
    (fun s he => (hw s (ht he)).1 (ho s he))
  have hL := sub_pos.mpr hv
  refine hj.congr (b := (T-r)/(‖v‖-r)) ((lt_div_iff₀ hL).mpr (by linarith)) ?_
  intro t h
  let s := radius t r ‖v‖
  have e : s = r+(‖v‖-r)*t := by unfold s radius; ring
  have hst : s ∈ Ioo r T := by
    rw [e]
    exact ⟨lt_add_of_pos_right _ (mul_pos hL h.1),by linarith [(lt_div_iff₀ hL).mp h.2]⟩
  obtain ⟨W,hW,hW'⟩ := (hw s (ht hst)).2
  have he : shrink t r v = s • ‖v‖⁻¹ • v := by
    unfold shrink scale s
    rw [div_eq_mul_inv,mul_smul]
  unfold spherical weight JacobiPair.area
  rw [he,←e]
  exact P.density_identity hu hW (ht hst).1 hW'

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem exterior (h : Physical μ Φ g)
    (D : Set X) (hD : ∀ y ∈ D, dist y x < dist y o + dist x o - 2*r₀)
    (l : ℝ) (hl : l ∈ Ioo (0:ℝ) 1) :
    Nonempty (NormalContraction μ D x l) := by
  refine G.contract h A.diff A.injective le_rfl hl (fun _ _ hy => dist_pos.mpr hy) ?_
  intro v hv hy hn
  obtain ⟨T,hT,hmin,ho⟩ := G.avoid hv hn (hD _ hy)
  exact A.jacobi le_rfl hn hT hmin ho

end RadialMap.GeodesicVariations

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- The radial contraction travels the actual distance between levels.
This extra equality is needed for passage to pointed annular limits. -/
def AlignedNormals (μ : Measure X) (o : X) (r₀ : ℝ) : Prop :=
  ∀ l ∈ Ioo (0 : ℝ) 1, ∃ C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀,
    ∀ y ∈ (closedBall o r₀)ᶜ \ C.cut, dist y (C.f y) = dist y o - dist (C.f y) o

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem AlignedNormals.endNormals (h : AlignedNormals μ o r₀) : EndNormals μ o r₀ :=
  fun l hl => (h l hl).nonempty

theorem aligned_of_variations (h : Physical μ Φ g) (hr₀ : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    ExteriorNormals μ o r₀ ∧ AlignedNormals μ o r₀ := by
  obtain ⟨G,A⟩ := hvar o
  constructor
  · refine ⟨G.radial_midpoint,fun x D _ hD l hl => ?_⟩
    obtain ⟨F,B⟩ := hvar x
    exact B.exterior h D hD l hl
  · intro l hl
    refine G.contract_aligned h A.diff A.injective hr₀ hl
      (fun _ hy _ => lt_of_not_ge (fun he => hy (mem_closedBall.mpr he))) ?_
    intro v hv _ hn
    have hp := hr₀.trans_lt hn
    obtain ⟨T,hT,_,hmin⟩ := G.extension hv hp (‖v‖+1) (by linarith)
    refine A.jacobi hr₀ hn hT hmin (fun s hs => ?_)
    rw [(G.ray_dist (RadialMap.unit_vector hp).1 (hp.trans hT) hmin
      (s := s) ⟨hr₀.trans hs.1.le,hs.2.le⟩).1]
    exact hs.1

theorem normals_of_variations (h : Physical μ Φ g) (hr₀ : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    ExteriorNormals μ o r₀ ∧ EndNormals μ o r₀ := by
  obtain ⟨E,H⟩ := aligned_of_variations h hr₀ hvar
  exact ⟨E,H.endNormals⟩

end StationaryEnds.RiemannianAppendix
