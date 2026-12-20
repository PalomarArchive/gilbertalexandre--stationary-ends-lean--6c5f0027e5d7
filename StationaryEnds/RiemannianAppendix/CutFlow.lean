module

public import StationaryEnds.RiemannianAppendix.CutSeparation

/-!
# Intrinsic collars and their incidence

Use a flow of the cutoff normalized gradient. Solving the scalar
equation for the level along a trajectory gives a quantitative collar.
Positive flow identifies the exterior side at each face, even if the
smoothed sublevel has other connected components. Compactness gives
finitely many sides. Their faces are precisely the connected components
of the frontier.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {C : RegularCut o R a D w}

def width (w : ℝ) := min (w/100) (1/100)

theorem width_pos (hw : 0 < w) : 0 < width w := by unfold width; positivity

/-- Flow of the normalized gradient cut off away from the band.
The initial scalar derivative is the pairing of the differential
with the normalized gradient vector. -/
structure Flow (C : RegularCut o R a D w) where
  H : ℝ → X → X
  cont : Continuous (fun z : ℝ × X => H z.1 z.2)
  zero : ∀ x, H 0 x = x
  add : ∀ s t x, H s (H t x) = H (s+t) x
  speed : ∀ x, |C.f o x - C.t| ≤ w / 20 →
    HasDerivAt (fun s => C.f o (H s x)) (C.q x ^ 2 / C.q x ^ 2) 0

namespace Flow

variable (F : Flow C) (hw : 0 < w)

theorem atTime (s : ℝ) : Continuous (F.H s) :=
  F.cont.comp (continuous_const.prodMk continuous_id)

theorem along (x : X) : Continuous (fun s => F.H s x) :=
  F.cont.comp (continuous_id.prodMk continuous_const)

include hw

theorem speed_one {s : ℝ} {x : X} (h : |C.f o (F.H s x) - C.t| ≤ w / 20) :
    HasDerivAt (fun t => C.f o (F.H t x)) 1 s := by
  have hq : C.q (F.H s x) ≠ 0 := by
    intro he
    have h' := C.band _ h
    rw [he,mul_zero,zero_mul] at h'
    exact hw.not_ge h'
  have h' := F.speed _ h
  rw [div_self (pow_ne_zero 2 hq)] at h'
  have h'' := HasDerivAt.comp_sub_const s s
    (show HasDerivAt (fun t => C.f o (F.H t (F.H s x))) 1 (s-s) by simpa)
  simpa only [F.add,sub_add_cancel] using h''

/-- First integrate the scalar ODE locally throughout the open band,
then continue it across the desired compact time interval. -/
theorem level {x : X} (hx : |C.f o x - C.t| ≤ width w)
    {s : ℝ} (hs : |s| ≤ width w) : C.f o (F.H s x) = C.f o x + s := by
  let f := fun t => C.f o (F.H t x)
  let g := fun t : ℝ => C.f o x + t
  let V := {t | f t = g t}
  let I := Icc (-width w) (width w)
  have hc : Continuous f := C.cont.comp (F.along x)
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr (width_pos hw).le,(width_pos hw).le⟩
  have h₁ : (0:ℝ) ∈ V := by simp [V,f,g,F.zero]
  have hsub : V ∩ I ⊆ interior V := by
    rintro t ⟨(ht : f t = g t),hi⟩
    have h' : |f t - C.t| < w / 20 := by
      rw [ht]
      unfold g
      have ht' : |t| ≤ width w := abs_le.mpr hi
      have hh : width w ≤ w/100 := min_le_left _ _
      rw [abs_lt]
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,hi.1,hi.2]
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      (((hc.sub continuous_const).abs).continuousAt (gt_mem_nhds h'))
    have hf' : ∀ u ∈ ball t δ, HasDerivAt f 1 u :=
      fun u hu => F.speed_one hw (le_of_lt (hball hu))
    have hg' : ∀ u, HasDerivAt g 1 u := fun u => (hasDerivAt_id' u).const_add _
    have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball t δ).isPreconnected
      (fun u hu => (hf' _ hu).differentiableAt.differentiableWithinAt)
      (fun u _ => (hg' u).differentiableAt.differentiableWithinAt)
      (fun u hu => (hf' _ hu).deriv.trans (hg' u).deriv.symm) (mem_ball_self hδ) ht
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hδ) (fun _ h => he h))
  have hcover : I ⊆ interior V := isPreconnected_Icc.subset_of_closure_inter_subset
    isOpen_interior ⟨0,h₀,hsub ⟨h₁,h₀⟩⟩ (fun _ h =>
      hsub ⟨closure_minimal interior_subset (isClosed_eq hc hg) h.1,h.2⟩)
  exact interior_subset (hcover (abs_le.mp hs))

variable [BorelSpace X] [LocallyConnectedSpace X] (hR : 0 < R)

include hR

theorem face_level {x : X} (hx : x ∈ frontier C.core) {s : ℝ} (hs : |s| ≤ width w) :
    C.f o (F.H s x) = C.t + s := by
  have he := C.boundary hR hx
  rw [F.level hw (by rw [he,sub_self,abs_zero]; exact (width_pos hw).le) hs,he]

theorem outside {x : X} (hx : x ∈ frontier C.core)
    {s : ℝ} (hs : s ∈ Ioc 0 (width w)) : F.H s x ∈ C.coreᶜ := by
  intro h
  have hh := C.sublevel h
  rw [F.face_level hw hR hx (by rw [abs_of_pos hs.1]; exact hs.2)] at hh
  linarith [hs.1]

omit [BorelSpace X] [LocallyConnectedSpace X] hR in
/-- Positive time cannot carry an exterior point into the core. If
the destination were there, the whole trajectory would be sublevel,
so the starting point would already be in that component. -/
theorem preserve {x : X} (hx : x ∈ C.coreᶜ) (h : |C.f o x - C.t| ≤ width w)
    {s : ℝ} (hs : s ∈ Icc 0 (width w)) : F.H s x ∈ C.coreᶜ := by
  intro he
  let V := (fun u => F.H u x) '' Icc 0 s
  have h₁ : F.H s x ∈ V := mem_image_of_mem _ (right_mem_Icc.mpr hs.1)
  have h₂ : x ∈ V := ⟨0,left_mem_Icc.mpr hs.1,F.zero x⟩
  have h₃ : IsPreconnected V := isPreconnected_Icc.image _ (F.along x).continuousOn
  have hs' := C.sublevel he
  rw [F.level hw h (by rw [abs_of_nonneg hs.1]; exact hs.2)] at hs'
  have hsub : V ⊆ {y | C.f o y ≤ C.t} := by
    rintro _ ⟨u,hu,rfl⟩
    change C.f o (F.H u x) ≤ C.t
    rw [F.level hw h (by rw [abs_of_nonneg hu.1]; exact hu.2.trans hs.2)]
    linarith [hu.2]
  apply hx
  unfold RegularCut.core Average.K
  rw [connectedComponentIn_eq he]
  exact h₃.subset_connectedComponentIn h₁ hsub h₂

omit [BorelSpace X] [LocallyConnectedSpace X] hR in
theorem preserve_side (P : Side C.core) {x : X} (hx : x ∈ P.U)
    (h : |C.f o x - C.t| ≤ width w) :
    F.H (width w) x ∈ P.U := by
  have hc := isPreconnected_Icc.image (s := Icc 0 (width w)) _ (F.along x).continuousOn
  have hm := P.maximal hc (image_subset_iff.mpr fun s hs => F.preserve hw (P.outside hx) h hs)
    ⟨x,⟨0,left_mem_Icc.mpr (width_pos hw).le,F.zero x⟩,hx⟩
  exact hm (mem_image_of_mem _ (right_mem_Icc.mpr (width_pos hw).le))

theorem positive_side (P : Side C.core) {x : X} (hx : x ∈ frontier P.U) :
    F.H (width w) x ∈ P.U := by
  have h₀ := P.frontier_subset (C.closed hR) hx
  have hw' : width w ∈ Ioc 0 (width w) := right_mem_Ioc.mpr (width_pos hw)
  refine P.closure_out (C.closed hR) ⟨mem_closure_iff_frequently.mpr ?_,F.outside hw hR h₀ hw'⟩
  have he : |C.f o x - C.t| < width w := by
    rw [C.boundary hR h₀,sub_self,abs_zero]
    exact width_pos hw
  have hh : ∀ᶠ y in 𝓝 x, |C.f o y - C.t| ≤ width w :=
    (C.cont.sub continuous_const).abs.continuousAt (ge_mem_nhds he)
  have h := (mem_closure_iff_frequently.mp hx.1).and_eventually hh
  exact (F.atTime (width w)).continuousAt.tendsto.frequently
    (h.mono fun y hy => F.preserve_side hw P hy.1 hy.2)

theorem side_of_positive {x : X} (hx : x ∈ frontier C.core)
    (P : Side C.core) (hp : F.H (width w) x ∈ P.U) : x ∈ frontier P.U := by
  have h₀ := width_pos hw
  have hc := isPreconnected_Ioc.image (s := Ioc 0 (width w)) _ (F.along x).continuousOn
  have hm := P.maximal hc (image_subset_iff.mpr fun s hs => F.outside hw hR hx hs)
    ⟨_,mem_image_of_mem _ (right_mem_Ioc.mpr h₀),hp⟩
  have h : (0:ℝ) ∈ closure (Ioc 0 (width w)) := by
    rw [closure_Ioc h₀.ne]
    exact left_mem_Icc.mpr h₀.le
  have he : F.H 0 x ∈ closure P.U :=
    closure_mono hm (image_closure_subset_closure_image (F.along x) (mem_image_of_mem _ h))
  rw [F.zero] at he
  exact ⟨he,fun h' => P.outside (interior_subset h') ((C.closed hR).frontier_subset hx)⟩

include F

theorem disjoint (P Q : Side C.core) (h : P ≠ Q) : Disjoint (frontier P.U) (frontier Q.U) :=
  disjoint_left.mpr fun _ hx hy => h (P.eq_of_mem Q (F.positive_side hw hR P hx)
    (F.positive_side hw hR Q hy))

theorem union : (⋃ P : Side C.core, frontier P.U) = frontier C.core := by
  refine Subset.antisymm (iUnion_subset fun P => P.frontier_subset (C.closed hR)) ?_
  intro x hx
  have h := F.outside hw hR hx (right_mem_Ioc.mpr (width_pos hw))
  exact mem_iUnion.mpr ⟨Side.ofMem h,F.side_of_positive hw hR hx _ (Side.ofMem_mem h)⟩

variable [PreconnectedSpace X]

theorem face (Φ : E3 ≃ₜ X) (P : Side C.core) {x : X} (hx : x ∈ frontier P.U) :
    frontier P.U = connectedComponentIn (frontier C.core) x := by
  have hc := P.face_connected Φ (C.closed hR) (C.connected hR)
  refine Subset.antisymm (hc.isPreconnected.subset_connectedComponentIn hx
    (P.frontier_subset (C.closed hR))) ?_
  let V := connectedComponentIn (frontier C.core) x
  have hs : V ⊆ frontier C.core := connectedComponentIn_subset _ _
  have he : IsPreconnected V := isPreconnected_connectedComponentIn
  have hi : x ∈ V := mem_connectedComponentIn (P.frontier_subset (C.closed hR) hx)
  have hm := P.maximal (he.image _ (F.atTime (width w)).continuousOn)
    (image_subset_iff.mpr fun y hy => F.outside hw hR (hs hy)
      (right_mem_Ioc.mpr (width_pos hw)))
    ⟨_,mem_image_of_mem _ hi,F.positive_side hw hR _ hx⟩
  exact fun y hy => F.side_of_positive hw hR (hs hy) P (hm (mem_image_of_mem _ hy))

theorem finite [ProperSpace X] : Finite (Side C.core) := by
  classical
  let U := fun P : Side C.core => F.H (width w) ⁻¹' P.U
  have hc := (C.compact hR).of_isClosed_subset isClosed_frontier
    ((C.closed hR).frontier_subset)
  have hcov : frontier C.core ⊆ ⋃ P, U P := by
    rw [← F.union hw hR]
    exact iUnion_mono (fun P _ h => F.positive_side hw hR P h)
  obtain ⟨B,hB⟩ := hc.elim_finite_subcover U
    (fun P => (P.isOpen (C.closed hR)).preimage (F.atTime _)) hcov
  apply finite_univ_iff.mp
  refine B.finite_toSet.subset ?_
  intro P _
  obtain ⟨x,hx⟩ := P.boundary (C.connected hR).nonempty
  obtain ⟨Q,hQ,hq⟩ := mem_iUnion₂.mp (hB (P.frontier_subset (C.closed hR) hx))
  exact (P.eq_of_mem Q (F.positive_side hw hR _ hx) hq).symm ▸ hQ


omit [PreconnectedSpace X] hw hR in
def tube (P : Side C.core) :=
  (fun z : ℝ × X => F.H z.1 z.2) '' (Icc (-width w) (width w) ×ˢ frontier P.U)

omit [PreconnectedSpace X] in
theorem injection {x y : X} (hx : x ∈ frontier C.core) (hy : y ∈ frontier C.core)
    {s t : ℝ} (hs : |s| ≤ width w) (ht : |t| ≤ width w) (h : F.H s x = F.H t y) :
    s = t ∧ x = y := by
  have e := F.face_level hw hR hx hs
  rw [h,F.face_level hw hR hy ht] at e
  have hst : s = t := add_left_cancel e.symm
  subst t
  have h' := congrArg (F.H (-s)) h
  simpa [F.add,F.zero] using h'

omit [PreconnectedSpace X] in
theorem tube_disjoint (P Q : Side C.core) (h : P ≠ Q) : Disjoint (F.tube P) (F.tube Q) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩ ⟨⟨t,y⟩,⟨ht,hy⟩,he⟩
  have hxy := F.injection hw hR (Q.frontier_subset (C.closed hR) hy)
    (P.frontier_subset (C.closed hR) hx) (abs_le.mpr ht) (abs_le.mpr hs) he
  exact disjoint_left.mp (F.disjoint hw hR P Q h) hx (hxy.2 ▸ hy)

omit [PreconnectedSpace X] hw in
theorem tube_compact [ProperSpace X] (P : Side C.core) : IsCompact (F.tube P) := by
  have hp := (C.compact hR).of_isClosed_subset isClosed_frontier (P.frontier_mem (C.closed hR))
  exact (isCompact_Icc.prod hp).image F.cont

omit [PreconnectedSpace X] in
theorem tube_outer (P : Side C.core) : F.tube P ⊆ ball o (2 * R) := by
  rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
  apply mem_ball.mpr
  apply (div_lt_iff₀ hR).mp
  have hc := (abs_le.mp (C.close hR o (F.H s x))).1
  rw [F.face_level hw hR (P.frontier_subset (C.closed hR) hx) (abs_le.mpr hs)] at hc
  change dist (F.H s x) o / R < 2
  linarith [C.level.2,show s ≤ width w from hs.2,show width w ≤ 1/100 from min_le_right _ _]


end Flow
end Cut

end StationaryEnds.RiemannianAppendix
