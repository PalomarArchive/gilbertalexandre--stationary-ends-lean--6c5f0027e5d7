module

public import StationaryEnds.RiemannianAppendix.DiskStokes

/-!
# Stokes on compact regular faces

A finite family of smooth cutoffs reduces any form smooth along
the cut to forms carried by individual graph disks.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff

namespace Cut.Surface

variable {S : Set E3} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def RegularForm (S : Set E3) (f : E3 → V) : Prop := ∀ x ∈ S, ContDiffAt ℝ 1 f x

variable {J : (E3 → V) → ℝ}

theorem local_zero (hS : IsCompact S)
    (hd : ∀ f g, RegularForm S f → RegularForm S g → J (f - g) = J f - J g)
    (hz : ∀ f, (∀ x ∈ S, x ∉ tsupport f) → J f = 0)
    (hl : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ f, RegularForm S f → (∀ y ∈ S, y ∈ tsupport f → y ∈ U) →
      J f = 0)
    (f : E3 → V) (hf : RegularForm S f) : J f = 0 := by
  classical
  choose U hU hloc using fun x : S => hl x.val x.property
  choose r hr hr' using fun x : S => Metric.mem_nhds_iff.mp (hU x)
  let b (x : S) : ContDiffBump (x:E3) :=
    ⟨r x/4,r x/2,by have := hr x; positivity,by linarith [hr x]⟩
  let A (x : S) := ball (x:E3) (b x).rIn
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover A (fun _ => isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (b _).rIn_pos⟩)
  have hsub : ∀ x ∈ S, x ∈ tsupport f → ∃ i ∈ I, x ∈ A i :=
    fun x hx _ => by
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hI hx)
      exact ⟨i,hi,hy⟩
  clear hI
  induction I using Finset.induction_on generalizing f with
  | empty =>
    exact hz f (fun x hx hy => by simpa using hsub x hx hy)
  | @insert i I _ ih =>
    let g := fun x => b i x • f x
    have hg : RegularForm S g := fun x hx => (b i).contDiffAt.smul (hf x hx)
    have hg' : J g = 0 := by
      apply hloc i g hg
      intro y _ hy
      have ht := tsupport_smul_subset_left (b i) f hy
      rw [(b i).tsupport_eq] at ht
      exact hr' i (closedBall_subset_ball (by change r i/2 < r i; linarith [hr i]) ht)
    have hh : J (f - g) = 0 := by
      apply ih (f - g) (fun x hx => (hf x hx).sub (hg x hx))
      intro x hx hm
      have he : f - g = fun x => (1-b i x) • f x := by
        ext y
        simp [g,sub_smul]
      rw [he] at hm
      obtain ⟨j,hj,hxj⟩ := hsub _ hx (tsupport_smul_subset_right _ _ hm)
      rcases Finset.mem_insert.mp hj with hji | h
      · subst j
        exfalso
        refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hm
        filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
        simp [(b i).one_of_mem_closedBall (ball_subset_closedBall hy)]
      exact ⟨j,h,hxj⟩
    rw [hd f g hf hg,hg',sub_zero] at hh
    exact hh

end Cut.Surface



namespace Cut.FaceAtlas

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable [ProperSpace X]
include B

theorem stokes (W : Stokes.Form E3)
    (hw : ∀ p ∈ face Φ P, ContDiffAt ℝ 1 W p) :
    (∫ x : face Φ P, curl (normal (T.pull Φ)) W x.val ∂A.euclidean) = 0 := by
  let N := normal (T.pull Φ)
  let J := fun V : Stokes.Form E3 => ∫ x : face Φ P, curl N V x.val ∂A.euclidean
  have hi (V : Stokes.Form E3) (hV : RegularForm (face Φ P) V) :
      Integrable (fun x : face Φ P => curl N V x.val) A.euclidean := by
    refine A.integrable_on_face B.scale ?_
    intro x hx
    obtain ⟨hf,hne,_⟩ := defining B hx
    exact (curl_continuous (normal_smooth hf hne).continuousAt (hV _ hx)).continuousWithinAt
  refine local_zero (J := J) (compact B.scale P Φ) ?_ ?_ ?_ W hw
  · intro f g hf hg
    unfold J
    rw [← integral_sub (hi f hf) (hi g hg)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold curl
    rw [fderiv_sub ((hf _ x.property).differentiableAt one_ne_zero)
      ((hg _ x.property).differentiableAt one_ne_zero)]
    simp only [sub_apply]
    ring
  · intro f hf
    unfold J
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [curl,(notMem_tsupport_iff_eventuallyEq.mp (hf _ x.property)).fderiv_eq]
    simp
  intro x hx
  obtain ⟨Y,hY⟩ := B.F.disk B.scale B.regular hx
  obtain ⟨U,hU,hs⟩ := eventually_iff_exists_mem.mp (Y.near hY)
  refine ⟨U,hU,?_⟩
  intro f hf h
  exact Y.stokes A B (fun y hy h' => hs _ (h _ hy h') hy) hf

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
