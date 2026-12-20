module

public import StationaryEnds.RiemannianAppendix.SmoothWinding

/-!
# Intersection of arbitrary rectifiable representatives on a torus

Lift each circle coordinate of both curves and approximate uniformly
with the winding increments fixed. Compactness leaves a gap between
the disjoint images. The determinant integral on a smooth parameter
square therefore computes the intersection of the original loops.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

/-- The ordinary product torus with the unit angular square. -/
def flatTorus : TorusParameter (Circle × Circle) where
  φ z := ((z.1:Circle),(z.2:Circle))
  cont := ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd)
  first _ := by simp
  second _ := by simp
  fibers x y h := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have aux {a b : ℝ} (hab : (a:Circle) = (b:Circle)) : ∃ k : ℤ, b = a + k := by
      have hh : ((b-a:ℝ):Circle) = 0 := by rw [AddCircle.coe_sub,hab,sub_self]
      obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hh
      have he : (k:ℝ) = b-a := by simpa using hk
      exact ⟨k,by linarith⟩
    obtain ⟨k,hk⟩ := aux h₁
    obtain ⟨l,hl⟩ := aux h₂
    exact ⟨k,l,Prod.ext hk hl⟩
  horizontal := by
    have h : LipschitzOnWith 1 (fun t : ℝ => ((t:Circle),(0:Circle))) (Icc 0 1) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro t _ s _
      simpa [Prod.dist_eq] using Sard.circle_dist t s
    have hf := h.locallyBoundedVariationOn 0 1 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa using hf
  vertical := by
    have h : LipschitzOnWith 1 (fun t : ℝ => ((0:Circle),(t:Circle))) (Icc 0 1) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro t _ s _
      simpa [Prod.dist_eq] using Sard.circle_dist t s
    have hf := h.locallyBoundedVariationOn 0 1 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa using hf
  density _ := 1
  positive _ := zero_lt_one
  regular := continuous_const

variable {T : Type*} [MetricSpace T] (e : T ≃ₜ Circle × Circle)

def windingSlope (γ : RectLoop T) : Slope :=
  ((winding ⟨_,e.continuous.fst⟩ γ:ℚ),(winding ⟨_,e.continuous.snd⟩ γ:ℚ))

theorem approx_windingSlope (γ : RectLoop T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : TorusCurve, windingSlope e γ = ((α.a:ℚ),(α.b:ℚ)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (α.pt flatTorus t) (e (γ.path t)) < δ := by
  obtain ⟨u,hu,pu,eu⟩ := smooth_winding ⟨_,e.continuous.fst⟩ γ hδ
  obtain ⟨v,hv,pv,ev⟩ := smooth_winding ⟨_,e.continuous.snd⟩ γ hδ
  refine ⟨⟨u,v,_,_,hu,hv,pu,pv⟩,rfl,fun t ht => ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (eu t ht) (ev t ht)

theorem winding_intersection (γ η : RectLoop T) (hd : Disjoint γ.trace η.trace) :
    (windingSlope e γ).1 * (windingSlope e η).2 =
    (windingSlope e γ).2 * (windingSlope e η).1 := by
  let q : Plane → ℝ := fun z => dist (e (γ.path z.1)) (e (η.path z.2))
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hp : ∀ z ∈ S, 0 < q z := by
    intro z hz
    apply dist_pos.mpr
    intro hh
    exact disjoint_left.mp hd ⟨z.1,hz.1,e.injective hh⟩ ⟨z.2,hz.2,rfl⟩
  have h₁ : MapsTo Prod.fst S (Icc 0 1) := fun _ hz => hz.1
  have h₂ : MapsTo Prod.snd S (Icc 0 1) := fun _ hz => hz.2
  have hq : ContinuousOn q S :=
    fun x hx => (e.continuous.comp_continuousOn
      (γ.continuous.comp continuousOn_fst h₁) x hx).dist
      (e.continuous.comp_continuousOn (η.continuous.comp continuousOn_snd h₂) x hx)
  obtain ⟨ε,hε,hbound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hq hp
  obtain ⟨α,hα,ha⟩ := approx_windingSlope e γ (show 0 < ε/2 by positivity)
  obtain ⟨β,hβ,hb⟩ := approx_windingSlope e η (show 0 < ε/2 by positivity)
  have h : Disjoint (α.trace flatTorus) (β.trace flatTorus) := by
    rw [disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hle : ε ≤ dist (e (γ.path s)) (e (η.path t)) := hbound (s,t) ⟨hs,ht⟩
    have ht' := hb t ht
    rw [he] at ht'
    have hs' := ha s hs
    rw [dist_comm] at hs'
    linarith [dist_triangle (e (γ.path s)) (α.pt flatTorus s) (e (η.path t))]
  simp only [hα,hβ]
  exact_mod_cast sub_eq_zero.mp (α.intersection β flatTorus h)

end Cut

end StationaryEnds.RiemannianAppendix
