module

public import StationaryEnds.Completion.SurfaceCalculus

/-!
# Normal retraction for compact regular surfaces

At points of the surface, the normal bundle map has bijective derivative.
Compactness upgrades local injectivity to one neighborhood of the entire
zero section. Its inverse provides a retraction preserving all tangent vectors.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- A smooth normal retraction on a neighborhood of the given surface. -/
structure Tube (S : Set E3) (N : E3 → E3) where
  R : E3 → E3
  retract : ∀ x ∈ S, R x = x
  near : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, R y ∈ S
  smooth : ∀ x ∈ S, ContDiffAt ℝ 2 R x
  tangent : ∀ x ∈ S, ∀ v : E3, ⟪v,N x⟫ = 0 → fderiv ℝ R x v = v

variable {S : Set E3} {N : E3 → E3} {x : E3} {f : E3 → ℝ}

def bundle (f : E3 → ℝ) (q : E3 × ℝ) :=
  (q.1 + q.2 • normal f q.1, f q.1)

theorem bundle_smooth (hf : ContDiffAt ℝ ∞ f x) (hn : fderiv ℝ f x ≠ 0) :
    ContDiffAt ℝ 2 (bundle f) (x,0) := by
  have hg := (normal_smooth hf hn).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  exact (contDiffAt_fst.add (contDiffAt_snd.smul (hg.comp (f := (Prod.fst : E3 × ℝ → E3)) (x,(0:ℝ))
    contDiffAt_fst))).prodMk ((hf.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp (f := (Prod.fst : E3 × ℝ → E3)) (x,(0:ℝ)) contDiffAt_fst)

theorem bundle_deriv (hf : ContDiffAt ℝ ∞ f x) (hn : fderiv ℝ f x ≠ 0)
    (v : E3) (a : ℝ) :
    fderiv ℝ (bundle f) (x,0) (v,a) = (v+a • normal f x,fderiv ℝ f x v) := by
  have h₁ := (ContinuousLinearMap.fst ℝ E3 ℝ).hasFDerivAt (x := (x,0))
  have h₂ := (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt (x := (x,0))
  have hg := ((normal_smooth hf hn).differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) (x,0) h₁
  have hu := (hf.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) (x,0) h₁
  have he := ((h₁.fun_add (h₂.fun_smul hg)).prodMk hu).fderiv
  exact (DFunLike.congr_fun he (v,a)).trans (by simp)

theorem bundle_iso (hf : ContDiffAt ℝ ∞ f x) (hn : fderiv ℝ f x ≠ 0) :
    ∃ L : (E3 × ℝ) ≃L[ℝ] (E3 × ℝ), HasFDerivAt (bundle f) (L : _ →L[ℝ] _) (x,0) := by
  let A := fderiv ℝ (bundle f) (x,0)
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,a⟩ he
    change fderiv ℝ (bundle f) (x,0) (v,a) = 0 at he
    rw [bundle_deriv hf hn] at he
    have h₁ : v+a • normal f x = 0 := congrArg Prod.fst he
    have h₂ : fderiv ℝ f x v = 0 := congrArg Prod.snd he
    have hz := congrArg (inner ℝ (normal f x)) h₁
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      normal_unit hn,normal_dot,h₂] at hz
    have ha : a = 0 := by simpa using hz
    subst a
    simp only [zero_smul,add_zero] at h₁
    rw [h₁]
    rfl
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  exact ⟨L,((bundle_smooth hf hn).differentiableAt (by simp)).hasFDerivAt⟩

theorem bundle_nearby (B : Embedded S N)
    (h : ∀ x ∈ S, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0) :
    ∃ U ∈ 𝓝ˢ (S ×ˢ ({0} : Set ℝ)), InjOn (bundle f) U := by
  apply Set.InjOn.exists_mem_nhdsSet _ (B.compact.prod isCompact_singleton)
  · rintro ⟨x,a⟩ ⟨hx,ha⟩
    obtain rfl : a = 0 := ha
    exact (bundle_smooth (h _ hx).1 (h _ hx).2).continuousAt
  · rintro ⟨x,a⟩ ⟨hx,ha⟩
    obtain rfl : a = 0 := ha
    have hs := bundle_smooth (h _ hx).1 (h _ hx).2
    obtain ⟨L,hL⟩ := bundle_iso (h _ hx).1 (h _ hx).2
    let e := hs.toOpenPartialHomeomorph _ hL (by simp)
    exact ⟨e.source,e.open_source.mem_nhds
      (hs.mem_toOpenPartialHomeomorph_source hL (by simp)),e.injOn⟩
  · rintro ⟨x,a⟩ ⟨_,ha⟩ ⟨y,b⟩ ⟨_,hb⟩ hxy
    obtain rfl : a = 0 := ha
    obtain rfl : b = 0 := hb
    simpa [bundle] using congrArg Prod.fst hxy

theorem Embedded.tube (B : Embedded S N) : Nonempty (Tube S N) := by
  obtain ⟨f,t,rfl,h⟩ := B.level
  obtain ⟨U,hU,hi⟩ := bundle_nearby B (f := f) (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩)
  let Q := Function.invFunOn (bundle f) U
  let R := fun x => (Q (x,t)).1
  have h0 (x) (hx : x ∈ S) : bundle f (x,0) = (x,t) := by
    simp [bundle,(h x hx).2.2.self_of_nhds.mp hx]
  have hU' (x) (hx : x ∈ S) : U ∈ 𝓝 (x,(0:ℝ)) :=
    mem_nhdsSet_iff_forall.mp hU _ ⟨hx,rfl⟩
  have hQ (x) (hx : x ∈ S) : Q (x,t) = (x,0) := by
    rw [← h0 x hx]
    exact hi.leftInvOn_invFunOn (mem_of_mem_nhds (hU' x hx))
  have hs (x) (hx : x ∈ S) :
      ContDiffAt ℝ 2 Q (x,t) ∧ ∀ᶠ z in 𝓝 (x,t), bundle f (Q z) = z := by
    have hc := bundle_smooth (h x hx).1 (h x hx).2.1
    obtain ⟨L,hL⟩ := bundle_iso (h x hx).1 (h x hx).2.1
    let e := hc.toOpenPartialHomeomorph _ hL (by simp)
    have he : (x,(0:ℝ)) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hL (by simp)
    have hf : e (x,0) = (x,t) := h0 x hx
    have ht := e.map_source he
    rw [hf] at ht
    have he' : e.symm (x,t) = (x,0) := by rw [← hf]; exact e.left_inv he
    have hh : ContDiffAt ℝ 2 e.symm (x,t) := by
      rw [← hf]
      exact hc.to_localInverse hL (by simp)
    have hu := hh.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (e.symm (x,t)) by rw [he']; exact hU' x hx)
    have hq : Q =ᶠ[𝓝 (x,t)] e.symm := by
      filter_upwards [hu,e.open_target.mem_nhds ht] with z hz hz'
      have hz'' : bundle f (e.symm z) = z := e.right_inv hz'
      exact (congrArg Q hz''.symm).trans (hi.leftInvOn_invFunOn hz)
    refine ⟨hh.congr_of_eventuallyEq hq,?_⟩
    filter_upwards [hq,e.open_target.mem_nhds ht] with z hz hz'
    rw [hz]
    exact e.right_inv hz'
  have hr (x) (hx : x ∈ S) : ContDiffAt ℝ 2 R x :=
    (((hs x hx).1).comp (f := fun z => (z,t)) x (by fun_prop)).fst
  refine ⟨R,fun x hx => congrArg Prod.fst (hQ x hx),?_,hr,?_⟩
  · intro x hx
    have hm : Tendsto R (𝓝 x) (𝓝 x) := by
      have hc := (hr x hx).continuousAt
      rwa [ContinuousAt,show R x = x from congrArg Prod.fst (hQ x hx)] at hc
    have he : ContinuousAt (fun z : E3 => (z,t)) x := by fun_prop
    filter_upwards [hm.eventually (h x hx).2.2,he.eventually (hs x hx).2] with y hy hy'
    exact hy.mpr (congrArg Prod.snd hy')
  · intro x hx v hv
    have hF := bundle_smooth (h x hx).1 (h x hx).2.1
    have hG := (hs x hx).1
    have hcomp : Q ∘ bundle f =ᶠ[𝓝 (x,(0:ℝ))] id := by
      filter_upwards [hU' x hx] with z hz
      exact hi.leftInvOn_invFunOn hz
    have he := hcomp.fderiv_eq (𝕜 := ℝ)
    have hD : DifferentiableAt ℝ Q (bundle f (x,0)) := by
      rw [h0 x hx]
      exact hG.differentiableAt (by simp)
    rw [fderiv_comp _ hD (hF.differentiableAt (by simp)),h0 x hx,fderiv_id] at he
    have hw : fderiv ℝ f x v = 0 := by
      rw [real_inner_comm,normal_dot] at hv
      exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (h x hx).2.1))
    have hz := DFunLike.congr_fun he (v,(0:ℝ))
    rw [ContinuousLinearMap.comp_apply,bundle_deriv (h x hx).1 (h x hx).2.1,
      hw,zero_smul,add_zero,ContinuousLinearMap.id_apply] at hz
    have hR := (((hG.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun z : E3 => (z,t)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const t x))).fst).fderiv
    exact (DFunLike.congr_fun hR v).trans (congrArg Prod.fst hz)

theorem Tube.map_tangent (T : Tube S N) (B : Embedded S N) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, ∀ v, ⟪fderiv ℝ T.R y v,N (T.R y)⟫ = 0 := by
  obtain ⟨f,t,rfl,h⟩ := B.level
  filter_upwards [T.near _ hx,eventually_eventually_nhds.mpr (T.near _ hx),
    (T.smooth _ hx).eventually (by simp)] with y hy hh hd
  have he : f ∘ T.R =ᶠ[𝓝 y] fun _ => t :=
    hh.mono fun z hz => (h _ hz).2.2.self_of_nhds.mp hz
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((h _ hy).1.differentiableAt (by simp))
    (hd.differentiableAt (by simp)),fderiv_fun_const] at he'
  intro v
  rw [real_inner_comm,normal_dot,← ContinuousLinearMap.comp_apply,he']
  simp

theorem Tube.transport (T : Tube S N) (B : Embedded S N) {u : E3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hx : x ∈ S) (i : Fin 3) :
    D N i (u ∘ T.R) x = D N i u x := by
  have he : DifferentiableAt ℝ u (T.R x) := by rwa [T.retract x hx]
  rw [D,D,fderiv_comp _ he ((T.smooth x hx).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,T.tangent x hx _ (project_normal (B.unit hx) _),T.retract x hx]

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
