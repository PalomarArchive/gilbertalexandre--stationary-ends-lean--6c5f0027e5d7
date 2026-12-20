module

public import StationaryEnds.Completeness.AtlasCompleteness
public import StationaryEnds.Completeness.LocalReach

/-!
# Regularity of metric segments in the interior

In the complete local model, join two minimizing rays at a prescribed
interior time. The no-corner theorem fixes their common velocity. Using
either ray as a reference and varying the opposite endpoint proves that
the entire given metric segment is a smooth geodesic in these coordinates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion.Geometry

variable {g : E3 → Bil3} {C : MetricConnection g}

structure Line {g : E3 → Bil3} (C : MetricConnection g) (q u : ℝ → E3) : Prop where
  smooth : ContDiff ℝ ∞ q
  tangent : ∀ t, HasDerivAt q (u t) t
  motion : ∀ t, HasDerivAt u (-(C.Γ (q t) (u t) (u t))) t
  unit : ∀ t, g (q t) (u t) (u t) = 1

namespace Line

lemma arc (h : Line C q u) (a b : ℝ) : C.UnitArc a b q u :=
  ⟨⟨fun t _ => h.tangent t,fun t _ => h.motion t⟩,fun t _ => h.unit t⟩

lemma reverse (h : Line C q u) : Line C (fun t => q (-t)) (fun t => -u (-t)) := by
  refine ⟨h.smooth.comp contDiff_neg,fun t => ?_,fun t => ?_,fun t => ?_⟩
  · simpa [Function.comp_def] using (h.tangent (-t)).scomp t ((hasDerivAt_id' t).neg)
  · simpa [Function.comp_def] using! ((h.motion (-t)).scomp t ((hasDerivAt_id' t).neg)).neg
  simp [h.unit]

lemma agrees {p v : ℝ → E3} (h : Line C q u) (k : Line C p v)
    (ht : q t = p t) (hu : u t = v t) : q = p := by
  funext s
  rcases le_total t s with hs|hs
  · exact ((h.arc t s).toGeodesic.unique (k.arc t s).toGeodesic ht hu).1
      (right_mem_Icc.mpr hs)
  have he := ((h.reverse.arc (-t) (-s)).toGeodesic.unique
    (k.reverse.arc (-t) (-s)).toGeodesic (by simpa using ht)
      (by simpa using hu)).1 (right_mem_Icc.mpr (neg_le_neg hs))
  simpa using he

lemma connector (C : MetricConnection g) (hc : Coercive g)
    (v w : E3) (hab : a < b) (hd : modelDist C w v = b-a) :
    ∃ q u, Line C q u ∧ q a = v ∧ q b = w := by
  obtain ⟨B,hB⟩ := C.exists_orthonormal ((chart C).symm (chart C v))
  obtain ⟨P,_⟩ := coercive_exponential C hc (chart C) _ hB
  obtain ⟨z,hz,he⟩ := reaches_to (physical C) (approximates C) (physical C) hc P
    (y := chart C w) (fun _ _ => EventuallyEq.rfl)
  have hz' : ‖z‖ = b-a := he.trans hd
  obtain ⟨hu,hh⟩ := RadialMap.unit_vector (show 0 < ‖z‖ by rw [hz']; linarith)
  let p := ‖z‖⁻¹ • z
  let q := fun t => P.ray p (t-a)
  let u := fun t => P.vel p (t-a)
  refine ⟨q,u,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact P.smooth.comp ((contDiff_id.sub contDiff_const).smul contDiff_const)
  · intro t
    have he := (P.tangent p (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at he
    exact he
  · intro t
    have he := (P.equation p (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at he
    exact he
  · intro t
    unfold q u
    rw [P.speed,show ‖p‖ = 1 from hu,one_pow]
  · apply (chart C).injective
    simp [q,Exponential.ray,P.base]
  apply (chart C).injective
  simp only [q,Exponential.ray,p,← hz',hh,hz]

end Line

theorem model_line (C : MetricConnection g) (hc : Coercive g) (hab : a < b)
    (h : UnitArc (chart C ∘ q) (Icc a b)) :
    ∃ p v, Line C p v ∧ EqOn p q (Icc a b) := by
  have hd (s t : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      modelDist C (q t) (q s) = t-s :=
    (h t ⟨hs.trans hst.le,ht⟩ s ⟨hs,hst.le.trans ht⟩).trans
      (abs_of_pos (sub_pos.mpr hst))
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  obtain ⟨p,v,hp,h₀,h₁⟩ := Line.connector C hc _ _ ham (hd a m le_rfl ham hmb.le)
  obtain ⟨r,w,hr,h₂,h₃⟩ := Line.connector C hc _ _ hmb (hd m b ham.le hmb le_rfl)
  have hj : C.MinimizingJoin (chart C) a m b p v r w :=
    ⟨hp.arc _ _,hr.arc _ _,⟨ham,hmb⟩,h₁.trans h₂.symm,
      by rw [h₀,h₃]; exact hd a b le_rfl hab le_rfl⟩
  have hv := hj.no_corner (physical C)
  refine ⟨p,v,hp,fun t ht => ?_⟩
  rcases lt_trichotomy t m with htm|rfl|hmt
  · obtain ⟨α,β,hα,ha,hb⟩ := Line.connector C hc _ _ htm (hd t m ht.1 htm hmb.le)
    have hk : C.MinimizingJoin (chart C) t m b α β r w :=
      ⟨hα.arc _ _,hr.arc _ _,⟨htm,hmb⟩,hb.trans h₂.symm,
        by rw [ha,h₃]; exact hd t b ht.1 (htm.trans hmb) le_rfl⟩
    exact (congrFun (hp.agrees hα (h₁.trans hb.symm)
      (hv.trans (hk.no_corner (physical C)).symm)) t).trans ha
  · exact h₁
  obtain ⟨α,β,hα,ha,hb⟩ := Line.connector C hc _ _ hmt (hd m t ham.le hmt ht.2)
  have hk : C.MinimizingJoin (chart C) a m t p v α β :=
    ⟨hp.arc _ _,hα.arc _ _,⟨ham,hmt⟩,h₁.trans ha.symm,
      by rw [h₀,hb]; exact hd a t le_rfl (ham.trans hmt) ht.2⟩
  exact (congrFun (hp.agrees hα hk.join (hk.no_corner (physical C))) t).trans hb

lemma subinterval (hab : a < b) {r : ℝ} (hr : r ∈ Icc a b) {U : Set ℝ}
    (h : U ∈ 𝓝[Icc a b] r) :
    ∃ s t : ℝ, s < t ∧ Icc s t ∈ 𝓝[Icc a b] r ∧ Icc s t ⊆ U ∩ Icc a b := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  let s := max a (r-ε/2)
  let t := min b (r+ε/2)
  have hst : s < t := by
    unfold s t
    exact max_lt (lt_min hab (by linarith [hr.1]))
      (lt_min (by linarith [hr.2]) (by linarith))
  refine ⟨s,t,hst,?_,?_⟩
  · have h' := Icc_mem_nhds (show r-ε/2 < r by linarith) (show r < r+ε/2 by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h',self_mem_nhdsWithin] with x hx hx'
    exact ⟨max_le hx'.1 hx.1,le_min hx'.2 hx.2⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx.1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hx.2
  refine ⟨he ⟨?_,h₁,h₃⟩,h₁,h₃⟩
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

variable [T2Space X] [PreconnectedSpace X] {D : Core A} {r : ℝ} {p : ℝ → Point G D}

lemma UnitArc.local_line (h : UnitArc p (Icc a b)) (hab : a < b) (hr : r ∈ Icc a b)
    (hn : p r ≠ base G D) (hp : (p r).val ∈ (A.patch i).target)
    (C : MetricConnection g) (hc : Coercive g)
    (he : g =ᶠ[𝓝 ((A.patch i).symm (p r).val)] G.form i) :
    ∃ q u, Line C q u ∧
      ∀ᶠ t in 𝓝[Icc a b] r, q t ∈ (A.patch i).source ∧ A.patch i (q t) = (p t).val := by
  let e := A.patch i
  obtain ⟨V,hV,hv⟩ := local_model_val C hn hp he
  have ht := inter_mem hV (show Point.val ⁻¹' e.target ∈ 𝓝 (p r) from continuous_val hn
    (e.open_target.mem_nhds hp))
  obtain ⟨s,t,hst,hm,hs⟩ := subinterval hab hr
    (show p ⁻¹' _ ∈ 𝓝[Icc a b] r from h.continuous r hr ht)
  let q := fun x => e.symm (p x).val
  have hu : UnitArc (chart C ∘ q) (Icc s t) := by
    intro x hx y hy
    exact (hv _ (hs hx).1.1 _ (hs hy).1.1).1.symm.trans (h _ (hs hx).2 _ (hs hy).2)
  obtain ⟨q',u,hl,hq⟩ := model_line C hc hst hu
  refine ⟨q',u,hl,?_⟩
  filter_upwards [hm] with x hx
  rw [hq hx]
  exact ⟨e.map_target (hs hx).1.2,e.right_inv (hs hx).1.2⟩

end StationaryEnds.Completeness.Full
