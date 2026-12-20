module

public import StationaryEnds.RiemannianAppendix.SpinFrames

/-!
# Covering map of unit rotors

A local section over each oriented orthonormal pair gives global
smooth lifts on simply connected parameter spaces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

abbrev Rotor := sphere (0 : ℍ) 1
abbrev FramePair := { p : E3 × E3 // Pair p.1 p.2 }

lemma rotor_unit (q : Rotor) : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property

def axesMap (q : Rotor) : FramePair := ⟨(act q.val i,act q.val j),act_pair (rotor_unit q)⟩

lemma rotor_lift (q : Rotor) : Lift (axesMap q).val.1 (axesMap q).val.2 q.val :=
  lift_act (rotor_unit q)

lemma continuous_axes : Continuous axesMap := by
  have hne : ∀ q : Rotor, q.val ≠ 0 := fun q => (rotor_lift q).nonzero
  unfold axesMap act
  fun_prop (disch := assumption)

lemma section_exists (q : ℍ) (p : FramePair) : ∃ r : Rotor, axesMap r = p ∧
    (project p.val.1 p.val.2 q ≠ 0 → r.val = sectionAt p.val.1 p.val.2 q) := by
  have ex (r : ℍ) (hr : project p.val.1 p.val.2 r ≠ 0) :=
    lift_sectionAt p.property hr

  by_cases h : project p.val.1 p.val.2 q ≠ 0
  · exact ⟨⟨_,mem_sphere_zero_iff_norm.mpr (ex q h).unit⟩,Subtype.ext (ex q h).recover,
      fun _ => rfl⟩
  obtain ⟨r,hr⟩ := project_exists p.val.1 p.val.2
  exact ⟨⟨_,mem_sphere_zero_iff_norm.mpr (ex r hr).unit⟩,Subtype.ext (ex r hr).recover,
    fun hq => False.elim (h hq)⟩

def branch (q : ℍ) (p : FramePair) : Rotor := (section_exists q p).choose

lemma branch_axes (q : ℍ) (p : FramePair) : axesMap (branch q p) = p :=
  (section_exists q p).choose_spec.1

lemma branch_lift (q : ℍ) (p : FramePair) : Lift p.val.1 p.val.2 (branch q p).val := by
  have h := rotor_lift (branch q p)
  rwa [branch_axes] at h

def patch (q : ℍ) := {p : FramePair | project p.val.1 p.val.2 q ≠ 0}

lemma patch_open (q : ℍ) : IsOpen (patch q) :=
  isOpen_ne_fun ((smooth_project q).continuous.comp continuous_subtype_val) continuous_const

lemma branch_continuous {q : ℍ} {p : FramePair} (hp : p ∈ patch q) :
    ContinuousAt (branch q) p := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  apply ContinuousAt.congr (f := fun r : FramePair => sectionAt r.val.1 r.val.2 q)
  · exact (smooth_sectionAt hp).continuousAt.comp continuous_subtype_val.continuousAt
  filter_upwards [(patch_open q).mem_nhds hp] with r hr
  exact ((section_exists q r).choose_spec.2 hr).symm

def sheet (q : ℍ) := {r : Rotor | axesMap r ∈ patch q ∧ ‖r.val - (branch q (axesMap r)).val‖ < 2}

lemma sheet_open (q : ℍ) : IsOpen (sheet q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have ht := (branch_continuous hr.1).comp (continuous_axes.continuousAt (x := r))
  have hu : ContinuousAt (fun r : Rotor => ‖r.val - (branch q (axesMap r)).val‖) r :=
    (continuous_subtype_val.continuousAt.sub (continuous_subtype_val.continuousAt.comp ht)).norm
  exact inter_mem (continuous_axes.continuousAt.preimage_mem_nhds
    ((patch_open q).mem_nhds hr.1)) (hu (gt_mem_nhds hr.2))

def localSection (q : ℍ) : OpenPartialHomeomorph Rotor FramePair where
  toFun := axesMap
  invFun := branch q
  source := sheet q
  target := patch q
  map_source' _ h := h.1
  map_target' p hp := by
    refine ⟨(branch_axes q p).symm ▸ hp,?_⟩
    simp [branch_axes]
  left_inv' r hr :=
    Subtype.ext ((rotor_lift r).eq_of_close (branch_lift q (axesMap r)) hr.2).symm
  right_inv' p _ := branch_axes q p
  continuousOn_toFun := continuous_axes.continuousOn
  continuousOn_invFun _ hp := (branch_continuous hp).continuousWithinAt
  open_source := sheet_open q
  open_target := patch_open q

theorem covering : IsCoveringMap axesMap := by
  let : CompactSpace Rotor := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  refine IsLocalHomeomorph.mk _ fun r => ⟨localSection r.val,?_,fun _ _ => rfl⟩
  have h := rotor_lift r
  refine ⟨h.project_ne,?_⟩
  change ‖r.val - (section_exists _ _).choose.val‖ < 2
  rw [(section_exists r.val (axesMap r)).choose_spec.2 h.project_ne,h.sectionAt_self]
  simp

variable {Y : Type*} [TopologicalSpace Y] {n m : Y → E3} {Q Q' : Y → ℍ}

theorem lift_pair [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [Nonempty Y]
    (hn : Continuous n) (hm : Continuous m) (hp : ∀ x, Pair (n x) (m x)) :
    ∃ Q : Y → ℍ, Continuous Q ∧ ∀ x, Lift (n x) (m x) (Q x) := by
  let p : C(Y,FramePair) := ⟨fun x => ⟨(n x,m x),hp x⟩,by fun_prop⟩
  let y₀ := Classical.arbitrary Y
  obtain ⟨R,⟨_,hR⟩,_⟩ := covering.existsUnique_continuousMap_lifts p y₀
    (branch 1 (p y₀)) (branch_axes _ _)
  refine ⟨fun x => (R x).val,continuous_subtype_val.comp R.continuous,fun x => ?_⟩
  have hh := rotor_lift (R x)
  rw [show axesMap (R x) = p x from congrFun hR x] at hh
  exact hh

lemma patch_open' (q : ℍ) : IsOpen {p : E3 × E3 | project p.1 p.2 q ≠ 0} :=
  isOpen_ne_fun (smooth_project q).continuous continuous_const

lemma lift_branch {x : Y} (hQ : ContinuousAt Q x) (hn : ContinuousAt n x)
    (hm : ContinuousAt m x) (h : ∀ᶠ y in 𝓝 x, Lift (n y) (m y) (Q y))
    (hp : ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) :
    Q =ᶠ[𝓝 x] fun y => sectionAt (n y) (m y) (Q x) := by
  have hx := h.self_of_nhds
  have hk := hn.prodMk hm

  have hb : ContinuousAt (fun y => sectionAt (n y) (m y) (Q x)) x :=
    (smooth_sectionAt (x := (n x,m x)) hx.project_ne).continuousAt.comp (f := fun y => (n y,m y)) hk
  have hu := (hQ.sub hb).norm (gt_mem_nhds (show ‖Q x - sectionAt (n x) (m x) (Q x)‖ < 2 by
    rw [hx.sectionAt_self]
    simp))
  filter_upwards [h,hp,hu,hk ((patch_open' (Q x)).mem_nhds hx.project_ne)] with y hy hy' hz hv
  exact hy.eq_of_close (lift_sectionAt hy' hv) hz

lemma smooth_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {n m : E → E3} {Q : E → ℍ} {k : ℕ∞ω}
    (hQ : ContinuousAt Q x) (hn : ContDiffAt ℝ k n x)
    (hm : ContDiffAt ℝ k m x) (h : ∀ᶠ y in 𝓝 x, Lift (n y) (m y) (Q y))
    (hp : ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) (hk : k ≤ ∞) :
    ContDiffAt ℝ k Q x :=
  (((smooth_sectionAt (x := (n x,m x)) h.self_of_nhds.project_ne).of_le hk).comp x (f := fun y => (n y,m y))
    (hn.prodMk hm)).congr_of_eventuallyEq (lift_branch hQ hn.continuousAt hm.continuousAt h hp)

lemma lift_sign [PreconnectedSpace Y] (hQ : Continuous Q) (hQ' : Continuous Q')
    (h : ∀ x, Lift (n x) (m x) (Q x)) (h' : ∀ x, Lift (n x) (m x) (Q' x)) :
    ∃ l : ℤ, ∀ x, Q' x = (-1:ℝ)^l • Q x := by
  let S := {x | Q' x = Q x}
  have hs : IsClosed S := isClosed_eq hQ' hQ
  have ht : Sᶜ = {x | Q' x = -Q x} := by
    ext x
    constructor
    · exact fun hn => ((h' x).eq_or_neg (h x)).resolve_left hn
    · intro hn he
      have ht : Q x = -Q x := (Eq.symm (show Q' x = Q x from he)).trans hn
      have hu : (2:ℝ) • Q x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact ht
      exact (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (h x).nonzero) hu
  have hc : IsClopen S := ⟨hs,isClosed_compl_iff.mp (by
    rw [ht]
    exact isClosed_eq hQ' hQ.neg)⟩
  rcases isClopen_iff.mp hc with he | hu
  · exact ⟨1, fun x => by
      simpa using ((h' x).eq_or_neg (h x)).resolve_left
        (show x ∉ S by simp [he])⟩
  exact ⟨0, fun x => by simpa using (show Q' x = Q x from (show x ∈ S by simp [hu]))⟩

end Spin

end StationaryEnds.RiemannianAppendix.Cut
