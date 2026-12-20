module

public import StationaryEnds.Completeness.CoreProjection
public import StationaryEnds.Completeness.MetricInterpolation

/-!
# Metric completeness on the uncollapsed end

An incomplete quotient produces a continuous unit-speed arc escaping
all compact sets. It stays entirely off the compact core. Subdivision
in small charts proves that its length in the original uncollapsed
Riemannian metric is finite.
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


lemma intrinsic_triangle (G : Riemannian A) (x y z : X) :
    intrinsic G x z ≤ intrinsic G x y + intrinsic G y z := by
  unfold intrinsic
  rw [ENNReal.iInf_add]
  refine le_iInf fun s => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hs => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun t => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ht => ?_
  rw [← ENNReal.ofReal_add hs.nonneg ht.nonneg]
  exact intrinsic_le (hs.join ht)

variable [T2Space X] [PreconnectedSpace X] {D : Core A}

lemma local_model_val {g : E3 → Bil3} (C : MetricConnection g) {p : Point G D}
    (h : p ≠ base G D) (hp : p.val ∈ (A.patch i).target)
    (he : g =ᶠ[𝓝 ((A.patch i).symm p.val)] G.form i) :
    ∃ V ∈ 𝓝 p, ∀ v ∈ V, ∀ w ∈ V,
      dist v w = modelDist C ((A.patch i).symm v.val) ((A.patch i).symm w.val) ∧
      intrinsic G v.val w.val = ENNReal.ofReal (dist v w) := by
  let e := A.patch i
  have hv := (outside_iff p).mpr h
  obtain ⟨U,hU,hu⟩ := Riemannian.local_model C (e.map_target hp) he (D := D)
    (by rwa [e.right_inv hp])
  have hm := inter_mem (e.open_target.mem_nhds hp) (e.continuousAt_symm hp hU)
  refine ⟨Point.val ⁻¹' _,continuous_val h hm,?_⟩
  intro v hv w hw
  obtain ⟨h₁,h₂⟩ := hu _ hv.2 _ hw.2
  rw [e.right_inv hv.1,e.right_inv hw.1] at h₁ h₂
  exact ⟨h₁,h₂.trans (congrArg ENNReal.ofReal h₁.symm)⟩

lemma local_intrinsic {p : Point G D} (h : p ≠ base G D) :
    ∃ V ∈ 𝓝 p, ∀ v ∈ V, ∀ w ∈ V,
      intrinsic G v.val w.val = ENNReal.ofReal (dist v w) := by
  obtain ⟨i,hi⟩ := A.cover p.val (D.outside ((outside_iff p).mpr h))
  obtain ⟨_,C,_,he⟩ := G.model ((A.patch i).map_target hi)
  obtain ⟨V,hV,hv⟩ := local_model_val C h hi he
  exact ⟨V,hV,fun _ hv' _ hw => (hv _ hv' _ hw).2⟩

variable {q : ℝ → Point G D}

lemma UnitArc.intrinsic_le (hq : UnitArc q (Icc a b))
    (hn : ∀ t ∈ Icc a b, q t ≠ base G D) (hab : a ≤ b) :
    intrinsic G (q a).val (q b).val ≤ ENNReal.ofReal (b-a) := by
  refine on_segment (P := fun s t => intrinsic G (q s).val (q t).val ≤ ENNReal.ofReal (t-s))
    hab ?_ ?_ ?_
  · rw [sub_self]
    exact Full.intrinsic_le (.stay _)
  · intro s t hs hst _ h₁ h₂
    have hh := (intrinsic_triangle _ _ _ _).trans (add_le_add h₁ h₂)
    rwa [← ENNReal.ofReal_add (sub_nonneg.mpr hs) (sub_nonneg.mpr hst),
      show s-a+(t-s) = t-a by ring] at hh
  intro r hr
  obtain ⟨V,hV,h⟩ := local_intrinsic (hn r hr)
  refine ⟨q ⁻¹' V,hq.continuous r hr hV,?_⟩
  intro s t hs hst ht hu
  rw [h _ (hu (left_mem_Icc.mpr hst)) _ (hu (right_mem_Icc.mpr hst)),
    hq _ ⟨hs,hst.trans ht⟩ _ ⟨hs.trans hst,ht⟩,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]

lemma UnitArc.finite (hq : UnitArc q (Ioc 0 b)) (hn : ∀ t ∈ Ioc 0 b, q t ≠ base G D) :
    curveLength G (fun t => (q t).val) b ≤ ENNReal.ofReal b := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => ?_
  have hf (n : ℕ) (h : Division b n t) :
      (∑ i ∈ Finset.range n, intrinsic G (q (t i)).val (q (t (i+1))).val) ≤
        ENNReal.ofReal (t n - t 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Division b n t :=
        ⟨fun i hi => h.1 i (by omega),fun i hi => h.2 i (by omega)⟩
      have hw := h.2 n (by omega)
      have hm : Icc (t n) (t (n+1)) ⊆ Ioc 0 b :=
        fun _ hx => ⟨(hs.1 n le_rfl).1.trans_le hx.1,hx.2.trans (h.1 _ le_rfl).2⟩
      have he := (hq.mono hm).intrinsic_le (fun _ hx => hn _ (hm hx)) hw
      have hl := add_le_add (ih hs) he
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs.first_le_last) (sub_nonneg.mpr hw),
        show t n - t 0 + (t (n+1)-t n) = t (n+1)-t 0 by ring] at hl
      rw [Finset.sum_range_succ]
      exact hl
  exact (hf n ht).trans (ENNReal.ofReal_le_ofReal
    ((sub_le_self _ (ht.1 0 (Nat.zero_le _)).1.le).trans (ht.1 _ le_rfl).2))

lemma val_cocompact : Tendsto Point.val (cocompact (Point G D)) (cocompact X) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  filter_upwards [(hK.image (continuous_project G D)).compl_mem_cocompact] with p hp
  exact fun h => hp ⟨p.val,h,project_val p⟩

variable [LocallyCompactSpace X]

theorem proper_of_complete (D : Core A) (hc : Complete G) : ProperSpace (Point G D) := by
  by_contra hn
  obtain ⟨b,q,hb,hq,ho,ht⟩ := incomplete_arc (intermediate G D) (base G D) hn
  have hh : ContinuousOn (fun t => (q t).val) (Ioc 0 b) :=
    fun t ht => (continuous_val (ho _ ht)).comp_continuousWithinAt (hq.continuous _ ht)
  have he := hc b hb _ hh (fun _ ht => D.outside ((outside_iff _).mpr (ho _ ht)))
    (val_cocompact.comp ht)
  exact (hq.finite ho).trans_lt ENNReal.ofReal_lt_top |>.ne he

theorem complete_iff_proper (G : Riemannian A) (D : Core A) :
    Complete G ↔ ProperSpace (Point G D) :=
  ⟨proper_of_complete D,fun _ => complete_of_proper D⟩

end StationaryEnds.Completeness.Full
