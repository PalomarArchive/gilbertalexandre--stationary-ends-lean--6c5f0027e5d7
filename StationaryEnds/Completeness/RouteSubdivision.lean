module

public import StationaryEnds.Completeness.ChartDistance

/-!
# Length estimates on small pieces of a route

A local absolute increment bound along smooth arcs passes to arbitrary
finite routes by subdivision. The intermediate value theorem on a route
retains a decomposition of the total cost at the crossing point.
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


lemma on_segment {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (hr : P a a)
    (hj : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P a s → P s t → P a t)
    (hl : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] x, ∀ s t,
      a ≤ s → s ≤ t → t ≤ b → Icc s t ⊆ U → P s t) : P a b := by
  have hc (x : Icc a b) : ∃ U : Set (Icc a b), IsOpen U ∧ x ∈ U ∧
      ∀ s t : Icc a b, s ≤ t → Icc s t ⊆ U → P s t := by
    obtain ⟨U,hU,h⟩ := hl x x.property
    have hu : Subtype.val ⁻¹' U ∈ 𝓝 x := by
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact preimage_mem_comap hU
    obtain ⟨V,hV,hV',hx⟩ := _root_.mem_nhds_iff.mp hu
    refine ⟨V,hV',hx,fun s t hst hs => h s t s.property.1 hst t.property.2 ?_⟩
    intro y hy
    exact hV (hs (show (⟨y,s.property.1.trans hy.1,hy.2.trans t.property.2⟩ : Icc a b) ∈ Icc s t
      from ⟨hy.1,hy.2⟩))
  choose U ho hx hp using hc
  obtain ⟨t,h₀,hm,⟨m,hm'⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have H (n : ℕ) : P a (t n) := by
    induction n with
    | zero => rwa [h₀]
    | succ n ih =>
      obtain ⟨i,hi⟩ := ht n
      have hs := hm (Nat.le_succ n)
      exact hj _ _ (t n).property.1 hs (t (n+1)).property.2 ih (hp i _ _ hs hi)
  simpa only [hm' m le_rfl] using H m

variable {D : Core A} {f : X → ℝ}

lemma Arc.absolute (h : Arc A i a b q u)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, ∀ {s t : ℝ},
      Arc A i s t q u → MapsTo (A.patch i ∘ q) (Icc s t) U →
      |f (A.patch i (q s)) - f (A.patch i (q t))| ≤ G.length i s t q u) :
    |f (A.patch i (q a)) - f (A.patch i (q b))| ≤ G.length i a b q u := by
  apply on_segment (P := fun s t =>
    |f (A.patch i (q s)) - f (A.patch i (q t))| ≤ G.length i s t q u) h.ordered
  · simp [Riemannian.length]
  · intro s t has hst htb hp hq
    exact (abs_sub_le _ _ _).trans ((add_le_add hp hq).trans_eq
      (G.length_split (h.sub le_rfl (has.trans hst) htb) ⟨has,hst⟩))
  intro x hx
  obtain ⟨U,hU,hu⟩ := hl (A.patch i (q x))
  exact ⟨_,h.continuous x hx hU,fun _ _ hs hst ht hm => hu (h.sub hs hst ht) hm⟩

lemma Route.absolute (h : Route G D.carrier x y s)
    (hk : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, f x = f y)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, ∀ {i : I} {s t : ℝ} {q u : ℝ → E3},
      Arc A i s t q u → MapsTo (A.patch i ∘ q) (Icc s t) U →
      |f (A.patch i (q s)) - f (A.patch i (q t))| ≤ G.length i s t q u) :
    |f x - f y| ≤ s := by
  induction h with
  | stay => simp
  | jump hx hy => simp [hk _ hx _ hy]
  | chart h => exact h.absolute fun x =>
      let ⟨U,hU,hu⟩ := hl x
      ⟨U,hU,fun ha => hu ha⟩
  | rev _ ih => rwa [abs_sub_comm]
  | join _ _ ih ik => exact (abs_sub_le _ _ _).trans (add_le_add ih ik)

lemma Route.crossing (h : Route G D.carrier x y s)
    (hk : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, f x = f y)
    (hf : Continuous f) (ht : t ∈ uIcc (f x) (f y)) :
    ∃ z l k, Route G D.carrier x z l ∧ Route G D.carrier z y k ∧ f z = t ∧ l+k = s := by
  induction h with
  | stay x =>
    have he : t = f x := by simpa using ht
    exact ⟨x,0,0,.stay x,.stay x,he.symm,zero_add _⟩
  | @jump x y hx hy =>
    have he : t = f x := by simpa [← hk _ hx _ hy] using ht
    exact ⟨x,0,0,.stay x,.jump hx hy,he.symm,zero_add _⟩
  | @chart i a b q u h =>
    have hc : ContinuousOn (f ∘ A.patch i ∘ q) (uIcc a b) := by
      rw [uIcc_of_le h.ordered]
      exact hf.comp_continuousOn h.continuous
    obtain ⟨r,hr,he⟩ := intermediate_value_uIcc hc ht
    rw [uIcc_of_le h.ordered] at hr
    exact ⟨_,_,_,.chart (h.sub le_rfl hr.1 hr.2),.chart (h.sub hr.1 hr.2 le_rfl),
      he,G.length_split h hr⟩
  | rev _ ih =>
    obtain ⟨z,l,k,h₁,h₂,he,hs⟩ := ih (by rwa [uIcc_comm])
    exact ⟨z,k,l,h₂.rev,h₁.rev,he,(add_comm _ _).trans hs⟩
  | @join x y z a b h k ih ik =>
    rcases uIcc_subset_uIcc_union_uIcc (b := f y) ht with hp|hp
    · obtain ⟨z,l,m,h₁,h₂,he,hs⟩ := ih hp
      exact ⟨z,l,m+b,h₁,h₂.join k,he,by rw [← add_assoc,hs]⟩
    obtain ⟨z,l,m,h₁,h₂,he,hs⟩ := ik hp
    exact ⟨z,a+l,m,h.join h₁,h₂,he,by rw [add_assoc,hs]⟩

end StationaryEnds.Completeness.Full
