module

public import StationaryEnds.RiemannianAppendix.AngularTube

/-!
# Constant integral periods across an angular tube

A single lift over all angles and the full time interval shows
that both winding increments agree on every parallel section.
Their values at the initial section are the actual circle periods.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

abbrev Row := ℤ × ℤ

def det₂ (v w : Row) : ℤ := v.1 * w.2 - v.2 * w.1

namespace Tube

variable (T : Tube) {θ ψ : E3 → Circle} {v w : Row}

def Regular (θ : E3 → Circle) : Prop := ∀ x ∈ T.band, SmoothAt θ x

def Indices (θ : E3 → Circle) (v : Row) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∃ f : Plane → ℝ, PeriodicLift f v.1 v.2 ∧
    ∀ z, (f z:Circle) = θ (T.slice t z)

theorem shift {u : ℝ × Plane → ℝ} (hu : Continuous u) (v : Plane)
    (he : ∀ p : ℝ × Plane, (u (p.1,p.2 + v):Circle) = (u p:Circle)) :
    ∃ k : ℤ, ∀ p : ℝ × Plane, u (p.1,p.2+v) = u p + k := by
  let q (p : ℝ × Plane) := u (p.1,p.2+v) - u p
  have hc : Continuous q := by unfold q; fun_prop
  have hz (p) : (q p : Circle) = 0 := by unfold q; rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp (hz 0)
  have heq : q = fun _ => q 0 := by
    refine (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hc continuous_const ?_ 0 rfl
    funext p
    exact (hz p).trans (hz 0).symm
  exact ⟨k,fun p => by
    have h : (k:ℝ) = q 0 := by simpa using hk
    have h' : u (p.1,p.2+v) - u p = q 0 := congrFun heq p
    linarith⟩

theorem periods (h : T.Regular θ) : ∃ v, T.Indices θ v := by
  let τ (t : ℝ) := projIcc (0:ℝ) 1 zero_le_one t
  let P (p : ℝ × Plane) := T.slice (τ p.1) p.2
  have hp : Continuous P := T.smooth.continuous.comp (splitL.symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd))
  have hc : Continuous (θ ∘ P) := continuous_iff_continuousAt.mpr fun p =>
    (h _ (T.slice_mem (τ p.1).property p.2)).continuousAt.comp (f := P) (hp.continuousAt (x := p))
  let g : C(ℝ × Plane,Circle) := ⟨_,hc⟩
  obtain ⟨u,⟨-,hu⟩,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g 0 (angle (g 0)) (angle_coe _)
  have he (p : ℝ × Plane) : (u p:Circle) = θ (T.slice (τ p.1) p.2) := congrFun hu p
  obtain ⟨a,ha⟩ := shift u.continuous (1,0)
    (fun p => by rw [he,he]; exact congrArg θ (T.first (time_lt (τ p.1).property) p.2))
  obtain ⟨b,hb⟩ := shift u.continuous (0,1)
    (fun p => by rw [he,he]; exact congrArg θ (T.second (time_lt (τ p.1).property) p.2))
  refine ⟨(a,b),fun t ht => ?_⟩
  have hh (z : Plane) : (u (t,z):Circle) = θ (T.slice t z) := by
    rw [he]
    simp [τ,projIcc_of_mem zero_le_one ht]
  refine ⟨fun z => u (t,z),⟨?_,fun z => ha (t,z),fun z => hb (t,z)⟩,hh⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  exact ((h _ (T.slice_mem ht z)).comp (T.slice_smooth t).contDiffAt).lift
    ((u.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
    (Eventually.of_forall hh)

namespace Indices

variable {T} (h : T.Indices θ v)

theorem sub (h : T.Indices θ v) (k : T.Indices ψ w) : T.Indices (θ - ψ) (v-w) := by
  intro t ht
  obtain ⟨f,hf,he⟩ := h t ht
  obtain ⟨g,hg,he'⟩ := k t ht
  refine ⟨f-g,⟨hf.smooth.sub hg.smooth,?_,?_⟩,?_⟩
  · intro z
    simp only [Pi.sub_apply,hf.first,hg.first,Prod.fst_sub,Int.cast_sub]
    ring
  · intro z
    simp only [Pi.sub_apply,hf.second,hg.second,Prod.snd_sub,Int.cast_sub]
    ring
  intro z
  rw [Pi.sub_apply,Pi.sub_apply,AddCircle.coe_sub,he,he']

include h in
theorem read {P : Type*} [MetricSpace P] (T' : TorusParameter P) (f : C(P,Circle))
    (hf : ∀ z, f (T'.φ z) = θ (T.slice 0 z)) :
    v = (winding f T'.meridian,winding f T'.longitude) := by
  obtain ⟨u,hu,he⟩ := h 0 (by simp)
  have hu' := T'.periods hu.smooth f (fun z => (he z).trans (hf z).symm)
  apply Prod.ext
  · exact Int.cast_injective (α := ℝ) (add_left_cancel ((hu.first 0).symm.trans (hu'.first 0)))
  exact Int.cast_injective (α := ℝ) (add_left_cancel ((hu.second 0).symm.trans (hu'.second 0)))

include h in
theorem compare {f : Plane → ℝ} (hf : PeriodicLift f w.1 w.2)
    (he : ∀ z, (f z:Circle) = θ (T.slice 0 z)) : v = w := by
  obtain ⟨u,hu,he'⟩ := h 0 (by simp)
  have hh : (fun z => u z - f z) = fun _ => u 0 - f 0 := by
    have hc := hu.smooth.continuous.sub hf.smooth.continuous
    refine (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hc continuous_const ?_ 0 rfl
    funext z
    change ((u z - f z:ℝ):Circle) = ((u 0 - f 0:ℝ):Circle)
    rw [AddCircle.coe_sub,AddCircle.coe_sub,he,he,he',he',sub_self,sub_self]
  apply Prod.ext
  · have ha : u (0+(1,0)) - f (0+(1,0)) = u 0 - f 0 := congrFun hh (0+(1,0))
    rw [hu.first,hf.first] at ha
    exact Int.cast_injective (α := ℝ) (by linarith)
  have ha : u (0+(0,1)) - f (0+(0,1)) = u 0 - f 0 := congrFun hh (0+(0,1))
  rw [hu.second,hf.second] at ha
  exact Int.cast_injective (α := ℝ) (by linarith)

include h in
theorem agree (k : T.Indices ψ w) (he : ∀ z, θ (T.slice 0 z) = ψ (T.slice 0 z)) : v = w := by
  obtain ⟨f,hf,he'⟩ := k 0 (by simp)
  exact h.compare hf (fun z => (he' z).trans (he z).symm)

include h in
theorem vanishes (hz : ∀ z, θ (T.slice 0 z) = 0) : v = 0 := by
  refine h.compare (f := fun _ => 0) ⟨contDiff_const,fun _ => by simp,fun _ => by simp⟩
    (fun z => by simp [hz])

end Indices

end Tube

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
