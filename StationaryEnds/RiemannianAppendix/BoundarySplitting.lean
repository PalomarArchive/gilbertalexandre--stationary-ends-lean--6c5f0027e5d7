module

public import StationaryEnds.RiemannianAppendix.BoundedContraction
public import StationaryEnds.RiemannianAppendix.ExteriorStokes

/-!
# Splitting the angular generators across the boundary

Any smooth transition on the collar is a difference of a phase
on the inside and one on the outside. Apply this construction to
the degree pairs on a selected torus. The resulting integral rows
differ by the prescribed pair there and agree everywhere else.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes

theorem SmoothAt.multiple {f : E3 → Circle} {x : E3} (h : SmoothAt f x) (k : ℤ) :
    SmoothAt (k • f) x := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun y => (k:ℝ) * g y,contDiffAt_const.mul hg,?_⟩
  filter_upwards [he] with y hy
  rw [← zsmul_eq_mul,AddCircle.coe_zsmul,hy,Pi.smul_apply]

namespace Region

variable {n : ℕ} {R : Region n} {θ : E3 → Circle}

theorem Transition.split (h : R.Transition θ) :
    ∃ f g : E3 → Circle, R.Inside f ∧ R.Outside g ∧
      ∀ x, |R.depth x| < 2 → f x - g x = θ x := by
  obtain ⟨r,hr,hb⟩ := R.ball_bound
  obtain ⟨p,hp,hm,hi,ho⟩ := bounded_radial hr
  obtain ⟨S⟩ := h.split_bounded hp (show 0 < r+1 by linarith) hm
  have he (x : E3) (hx : R.depth x ≤ 2) : p x = x := hi x (hb x hx)
  refine ⟨S.f,S.g,?_,?_,?_⟩
  · intro x hx
    exact S.left x (by rwa [he x hx.le])
  · intro x hx
    apply S.right
    rcases lt_or_ge ‖x‖ r with h'|h'
    · rwa [hi _ h']
    exact lt_trans (by norm_num : (-2:ℝ) < 2)
      (lt_of_not_ge (fun ht => (ho x h').not_gt (hb _ ht)))
  intro x hx
  have he' := he _ (abs_lt.mp hx).2.le
  exact (S.eq x (by rwa [he'])).trans (congrArg θ he')

variable (R : Region n) (i : Fin n) (v : Row)

open scoped Classical

def generator (x : E3) : Circle :=
  if x ∈ (R.T i).zone then
    v.1 • ((R.T i).angles x).1 + v.2 • ((R.T i).angles x).2 else 0

theorem generator_smooth : R.Transition (R.generator i v) := by
  intro x hx
  obtain ⟨j,hj,-,-⟩ := R.near hx
  by_cases h : j = i
  · subst j
    obtain ⟨ha,hb⟩ := (R.T i).angular_smooth hj
    refine ((ha.multiple v.1).add (hb.multiple v.2)).congr ?_
    filter_upwards [(R.T i).open_zone.mem_nhds hj] with y hy
    rw [generator,ite_eq_left hy]
    rfl
  refine (smooth_const 0 x).congr ?_
  filter_upwards [(R.T j).open_zone.mem_nhds hj] with y hy
  have hn : y ∉ (R.T i).zone := fun hi => h (R.unique hy hi)
  rw [generator,ite_eq_right hn]

theorem generator_eq (j : Fin n) (z : Plane) :
    R.generator i v ((R.T j).slice 0 z) =
      if j = i then v.1 • (z.1:Circle) + v.2 • (z.2:Circle) else 0 := by
  have hz := (R.T j).slice_zone (by norm_num : |(0:ℝ)| < 4) z
  by_cases h : j = i
  · subst j
    rw [generator,ite_eq_left hz,(R.T i).slice_angles (by norm_num),ite_eq_left rfl]
    rfl
  rw [generator,ite_eq_right (show (R.T j).slice 0 z ∉ (R.T i).zone from
    fun hi => h (R.unique hz hi)),ite_eq_right h]

theorem split_pair : ∃ f g : E3 → Circle, R.Inside f ∧ R.Outside g ∧
    ∃ p q : Fin n → Row, (∀ j, (R.T j).Indices f (p j)) ∧
      (∀ j, (R.T j).Indices g (q j)) ∧ ∀ j, p j - q j = if j = i then v else 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := (R.generator_smooth i v).split
  choose p hp using fun j => (R.T j).periods (hf.regular j)
  choose q hq using fun j => (R.T j).periods (hg.regular j)
  refine ⟨f,g,hf,hg,p,q,hp,hq,fun j => ?_⟩
  have h (z : Plane) : (f-g) ((R.T j).slice 0 z) =
      if j = i then v.1 • (z.1:Circle) + v.2 • (z.2:Circle) else 0 := by
    have hh := R.band_depth ((R.T j).slice_mem (left_mem_Icc.mpr zero_le_one) z)
    rw [Pi.sub_apply,he _ (show |R.depth ((R.T j).slice 0 z)| < 2 by
      rw [abs_of_nonneg hh.1]; linarith [hh.2]),R.generator_eq]
  have hh := (hp j).sub (hq j)
  by_cases hj : j = i
  · rw [ite_eq_left hj]
    let L := fun z : Plane => (v.1:ℝ) * z.1 + (v.2:ℝ) * z.2
    have hl : PeriodicLift L v.1 v.2 := by
      refine ⟨by unfold L; fun_prop,fun z => ?_,fun z => ?_⟩ <;>
        simp only [L,Prod.fst_add,Prod.snd_add] <;> ring
    refine hh.compare hl (fun z => ?_)
    rw [h,ite_eq_left hj]
    dsimp only [L]
    rw [← zsmul_eq_mul,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_zsmul]
  rw [ite_eq_right hj]
  exact hh.vanishes (fun z => by rw [h,ite_eq_right hj])

theorem exterior_nonzero :
    ∃ g : E3 → Circle, R.Outside g ∧ ∃ w : Row, (R.T i).Indices g w ∧ w ≠ 0 := by
  obtain ⟨f,g,hf,hg,p,q,hp,hq,h₁⟩ := R.split_pair i (1,0)
  obtain ⟨a,b,ha,hb,u,v,hu,hv,h₂⟩ := R.split_pair i (0,1)
  by_cases h : q i ≠ 0
  · exact ⟨g,hg,q i,hq i,h⟩
  by_cases h' : v i ≠ 0
  · exact ⟨b,hb,v i,hv i,h'⟩
  have h₀ : p i = (1,0) := by simpa [not_not.mp h] using h₁ i
  have h₀' : u i = (0,1) := by simpa [not_not.mp h'] using h₂ i
  have he := R.relation hf ha hp hu
  rw [Finset.sum_eq_single i] at he
  · norm_num [h₀,h₀',det₂] at he
  · intro j _ hj
    have he₁ : p j = q j := sub_eq_zero.mp (by simpa [hj] using h₁ j)
    have he₂ : u j = v j := sub_eq_zero.mp (by simpa [hj] using h₂ j)
    rw [he₁,he₂]
    exact R.exterior_relation j hg hb (hq j) (hv j)
  simp

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
