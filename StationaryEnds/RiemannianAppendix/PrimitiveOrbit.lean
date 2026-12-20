module

public import StationaryEnds.RiemannianAppendix.PrimitiveTransverse

/-!
# Complete integral curves of periodic continuously differentiable fields

Use the bounded field and its bounded derivative on a unit square.
Picard–Lindelöf on arbitrary finite intervals and uniqueness give
one complete integral curve with two derivatives in its time.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped NNReal

namespace Cut.Primitive

variable {f : Plane → Plane} {K M : ℝ≥0} {γ η : ℝ → Plane}

theorem solve_interval (hf : LipschitzWith K f) (hb : ∀ z, ‖f z‖ ≤ M)
    (x : Plane) (r : ℝ) (hr : 0 < r) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧ ∀ t ∈ Ioo (-r) r, HasDerivAt γ (f (γ t)) t := by
  let t₀ : Icc (-r) r := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  have h : IsPicardLindelof (fun _ => f) t₀ x (M * r.toNNReal) 0 M K := by
    refine ⟨fun _ _ => hf.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ z _ => hb z,?_⟩
    simp [t₀,Real.coe_toNNReal _ hr.le]
  obtain ⟨γ,hγ,hγ'⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ,hγ,fun t ht => (hγ' t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

theorem same_orbit (hf : LipschitzWith K f) {t : ℝ}
    (hγ : ∀ s, HasDerivAt γ (f (γ s)) s)
    (hη : ∀ s, HasDerivAt η (f (η s)) s) (he : γ t = η t) : γ = η :=
  ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ)
    (fun _ => hf.lipschitzOnWith) (fun s => ⟨hγ s,mem_univ _⟩)
    (fun s => ⟨hη s,mem_univ _⟩) he


theorem solve_global (hf : LipschitzWith K f) (hb : ∀ z, ‖f z‖ ≤ M) (x : Plane) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  let r (t : ℝ) := |t| + 1
  have hr (t) : 0 < r t := by unfold r; positivity
  choose Y hy hd using fun t => solve_interval hf hb x _ (hr t)
  let γ (t : ℝ) := Y t t
  refine ⟨γ,hy 0,fun t => ?_⟩
  have ht : t ∈ Ioo (-r t) (r t) := abs_lt.mp (by unfold r; linarith)
  refine (hd t t ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  let b := min (r s) (r t)
  have hb' := lt_min (hr s) (hr t)
  have hx : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb',hb'⟩
  have hs' : s ∈ Ioo (-b) b := abs_lt.mp (lt_min (by unfold r; linarith) (abs_lt.mpr hs))
  have hh (a : ℝ) (ha : b ≤ r a) (u) (hu : u ∈ Ioo (-b) b) :
      HasDerivAt (Y a) (f (Y a u)) u ∧ Y a u ∈ univ :=
    ⟨hd a u ⟨(neg_le_neg ha).trans_lt hu.1,hu.2.trans_le ha⟩,mem_univ _⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
    (fun _ _ => hf.lipschitzOnWith) hx (hh s (min_le_left _ _)) (hh t (min_le_right _ _))
    ((hy s).trans (hy t).symm) hs'

theorem orbit_smooth (hf : ContDiff ℝ 1 f)
    (hγ : ∀ s, HasDerivAt γ (f (γ s)) s) : ContDiff ℝ 2 γ := by
  have hd : Differentiable ℝ γ := fun _ => (hγ _).differentiableAt
  have he : deriv γ = f ∘ γ := funext fun s => (hγ s).deriv
  have hc : ContDiff ℝ 1 γ :=
    contDiff_one_iff_deriv.mpr ⟨hd,by rw [he]; exact hf.continuous.comp hd.continuous⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hd,by simp,by rw [he]; exact hf.comp hc⟩


theorem Invariant.derivative (hf : Invariant f) : Invariant (fderiv ℝ f) := by
  intro x y he
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers x y he
  have hh : (fun z : Plane => f (z + ((i:ℝ),(j:ℝ)))) = f :=
    funext fun z => hf _ _ (flatTorus.integer_shift z i j)
  rw [← fderiv_comp_add_right,hh]

theorem Invariant.lipschitz (h : Invariant f) (hf : ContDiff ℝ 1 f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K,hK⟩ := h.derivative.bound (hf.continuous_fderiv one_ne_zero)
  refine ⟨K.toNNReal,lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) ?_⟩
  intro x
  exact_mod_cast (hK x).trans (Real.le_coe_toNNReal K)

theorem Invariant.orbit (h : Invariant f) (hf : ContDiff ℝ 1 f) (x : Plane) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  obtain ⟨K,hK⟩ := h.lipschitz hf
  obtain ⟨M,hM⟩ := h.bound hf.continuous
  exact solve_global hK (M := M.toNNReal) (fun z => (hM z).trans (Real.le_coe_toNNReal M)) x

theorem shifted_solution (hγ : ∀ s, HasDerivAt γ (f (γ s)) s) (t s : ℝ) :
    HasDerivAt (fun u => γ (u+t)) (f (γ (s+t))) s := by
  simpa [Function.comp_def] using (hγ (s+t)).scomp s ((hasDerivAt_id' s).add_const t)

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
