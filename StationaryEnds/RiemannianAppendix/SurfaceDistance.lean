module

public import StationaryEnds.RiemannianAppendix.NormalControls

/-!
# Length distance on an actual cut face

The intrinsic distance is the infimum of lengths of finite chains of
regular arcs in the connected component of the frontier. Local face
patches and connectedness give a finite chain between every two
points in the same component. The ambient length estimate separates
distinct points.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {S : Set X}
variable {g : E3 → Bil3} {C : MetricConnection g}

def arcLength (g : E3 → Bil3) (γ : ℝ → E3) :=
  ∫ t in (0:ℝ)..1, normAt g (γ t,deriv γ t)

/-- Paths consisting of finitely many C¹ arcs, with either orientation. -/
inductive FaceRoute (g : E3 → Bil3) (Φ : E3 ≃ₜ X) (S : Set X) : X → X → ℝ → Prop
  | point {x} (hx : x ∈ S) : FaceRoute g Φ S x x 0
  | arc (γ : ℝ → E3) (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
      (hs : ∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) ∈ S) :
      FaceRoute g Φ S (Φ (γ 0)) (Φ (γ 1)) (arcLength g γ)
  | rev {x y a} (h : FaceRoute g Φ S x y a) : FaceRoute g Φ S y x a
  | add {x y z a b} (h : FaceRoute g Φ S x y a) (k : FaceRoute g Φ S y z b) :
      FaceRoute g Φ S x z (a+b)


namespace FaceRoute

theorem arc_integrable (C : MetricConnection g) {γ : ℝ → E3}
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) :
    IntervalIntegrable (fun t => normAt g (γ t,deriv γ t)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  intro t ht
  have hd : ContinuousAt (deriv γ) t :=
    ((hc t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  exact (C.continuous_normAt.continuousAt.comp
    ((hc t ht).continuousAt.prodMk hd)).continuousWithinAt

theorem lower [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    {x y : X} {l : ℝ} (e : FaceRoute g Φ S x y l) : dist x y ≤ l := by
  induction e with
  | point => simp
  | arc γ hc _ =>
    rw [dist_comm]
    exact h.length γ hc
  | rev _ ih => rw [dist_comm]; exact ih
  | add _ _ hx hy => exact (dist_triangle _ _ _).trans (add_le_add hx hy)

end FaceRoute

variable [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {P : Side T.core}

namespace GradientFlow

variable (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)

include F hR hw

theorem near_route {x : X} (hx : x ∈ frontier P.U) :
    ∀ᶠ y in 𝓝[frontier P.U] x, ∃ l, FaceRoute g Φ (frontier P.U) x y l := by
  obtain ⟨z,rfl⟩ := Φ.surjective x
  obtain ⟨B,hB⟩ := F.patch hR hw hx
  obtain ⟨u,hu,he⟩ := hB.self_of_nhds hx
  have he' : B.B u = z := Φ.injective he
  subst z
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (B.regular _ hu)
  have ht : Tendsto (B.p ∘ Φ.symm) (𝓝 (Φ (B.B u))) (𝓝 u) := by
    simpa [B.project hu] using (B.p.continuous.comp Φ.symm.continuous).tendsto (Φ (B.B u))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hB,ht.eventually (ball_mem_nhds _ hδ)] with y hy hy' h
  obtain ⟨v,hv,rfl⟩ := hy h
  have hm : v ∈ ball u δ := by simpa [B.project hv] using hy'
  let L := fun t : ℝ => u + t • (v-u)
  have hL (t) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ ball u δ := by
    have hr := (convex_ball u δ) (mem_ball_self hδ) hm (sub_nonneg.mpr ht.2) ht.1
      (by ring : (1-t)+t=1)
    rwa [show L t = (1-t) • u + t • v by unfold L; module]
  have hs : ContDiff ℝ 1 L := by unfold L; fun_prop
  let γ := B.B ∘ L
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t :=
    fun t ht => (hd (hL t ht)).1.comp t hs.contDiffAt
  have hh := FaceRoute.arc (g := g) (Φ := Φ) (S := frontier P.U) γ hc
    (fun t ht => (hd (hL t ht)).2.1)
  exact ⟨_,by simpa [γ,L] using hh⟩

variable [PreconnectedSpace X]

theorem route {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    ∃ l, FaceRoute g Φ (frontier P.U) x y l := by
  have hc := P.face_connected Φ (T.closed hR) (T.connected hR)
  refine hc.isPreconnected.induction₂
    (fun u v => ∃ l, FaceRoute g Φ (frontier P.U) u v l)
    (fun _ hu => F.near_route hR hw hu) ?_ ?_ hx hy
  · rintro _ _ _ _ _ _ ⟨_,hu⟩ ⟨_,hv⟩
    exact ⟨_,hu.add hv⟩
  · rintro _ _ _ _ ⟨_,h⟩
    exact ⟨_,h.rev⟩

end GradientFlow

/-- The domain of admissible lengths stays in one component. -/
def RegularCut.lengths (T : RegularCut o R a D w) (g : E3 → Bil3) (Φ : E3 ≃ₜ X)
    (x y : X) :=
  {l | FaceRoute g Φ (connectedComponentIn (frontier T.core) x) x y l}

/-- Distances are used only on pairs belonging to a common face.
The extension to pairs on different components uses ambient distance. -/
def RegularCut.distance (T : RegularCut o R a D w) (g : E3 → Bil3) (Φ : E3 ≃ₜ X)
    (x y : X) : ℝ := by
  classical
  exact (if (T.lengths g Φ x y).Nonempty then sInf (T.lengths g Φ x y) else dist x y) / R


namespace GradientFlow

variable [PreconnectedSpace X] {μ : Measure X}
variable (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)
include F hR hw

theorem lengths_nonempty {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    (T.lengths g Φ x y).Nonempty := by
  rw [RegularCut.lengths,← F.toFlow.face hw hR Φ P hx]
  exact F.route hR hw hx hy

theorem distance_eq {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    T.distance g Φ x y = sInf {l | FaceRoute g Φ (frontier P.U) x y l} / R := by
  rw [RegularCut.distance,ite_eq_left (F.lengths_nonempty hR hw hx hy),RegularCut.lengths,
    ← F.toFlow.face hw hR Φ P hx]

theorem distance_symm {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    T.distance g Φ x y = T.distance g Φ y x := by
  rw [F.distance_eq hR hw hx hy,F.distance_eq hR hw hy hx]
  have he : {l | FaceRoute g Φ (frontier P.U) x y l} =
      {l | FaceRoute g Φ (frontier P.U) y x l} := by
    ext l
    exact ⟨FaceRoute.rev,FaceRoute.rev⟩
  rw [he]

variable (h : Physical μ Φ g)
include h

theorem distance_lower {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    dist x y / R ≤ T.distance g Φ x y := by
  rw [F.distance_eq hR hw hx hy]
  exact div_le_div_of_nonneg_right (le_csInf (F.route hR hw hx hy)
    (fun _ hu => FaceRoute.lower h hu)) hR.le

theorem distance_le {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U)
    {l : ℝ} (hl : FaceRoute g Φ (frontier P.U) x y l) :
    T.distance g Φ x y ≤ l / R := by
  rw [F.distance_eq hR hw hx hy]
  exact div_le_div_of_nonneg_right (csInf_le ⟨dist x y,fun _ h' => FaceRoute.lower h h'⟩ hl) hR.le

theorem distance_refl {x : X} (hx : x ∈ frontier P.U) : T.distance g Φ x x = 0 := by
  exact le_antisymm (by simpa using F.distance_le hR hw h hx hx (FaceRoute.point hx))
    (by simpa using F.distance_lower hR hw h hx hx)

theorem distance_triangle {x y z : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U)
    (hz : z ∈ frontier P.U) :
    T.distance g Φ x z ≤ T.distance g Φ x y + T.distance g Φ y z := by
  rw [F.distance_eq hR hw hx hz,F.distance_eq hR hw hx hy,F.distance_eq hR hw hy hz,← add_div]
  apply div_le_div_of_nonneg_right _ hR.le
  apply sub_le_iff_le_add.mp
  refine le_csInf (F.route hR hw hx hy) ?_
  intro u hu
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  refine le_csInf (F.route hR hw hy hz) ?_
  intro v hv
  rw [sub_le_iff_le_add,add_comm]
  exact csInf_le ⟨dist x z,fun _ h' => FaceRoute.lower h h'⟩ (FaceRoute.add hu hv)

end GradientFlow

end Cut

end StationaryEnds.RiemannianAppendix
