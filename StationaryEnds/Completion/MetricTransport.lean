module

public import StationaryEnds.Completion.ExteriorConnection
public import StationaryEnds.Completion.VolterraTransport
public import StationaryEnds.Completion.RayTransportODE

/-! # Preservation of the metric under coframe transport

The transported Gram form and the ambient metric solve the same
linear equation along the path. The uniqueness argument includes
both endpoints of a closed parameter interval.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The inner products of a coframe. -/
noncomputable def gram (F : SpatialEnd) : SpatialForm :=
  ((flatForm ∘L F).flip ∘L F).flip

theorem gram_apply (F : SpatialEnd) (u v : E3) : gram F u v = ⟪F u,F v⟫ := rfl

/-- The linear metric evolution with given infinitesimal transport. -/
noncomputable def evolve (A : SpatialEnd) (G : SpatialForm) : SpatialForm :=
  G ∘L A + (G.flip ∘L A).flip

theorem evolve_apply (A : SpatialEnd) (G : SpatialForm) (u v : E3) :
    evolve A G u v = G (A u) v + G u (A v) := rfl

variable {a b t : ℝ} {U : ℝ → SpatialEnd} {G : ℝ → SpatialForm}
  {A : ℝ → SpatialEnd}


theorem evolve_lipschitz {A : SpatialEnd} (ha : ‖A‖ ≤ 1/2) :
    LipschitzWith 1 (evolve A) := by
  have flipNorm (G : SpatialForm) : ‖G.flip‖ = ‖G‖ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).norm_map G
  apply LipschitzWith.of_dist_le_mul
  intro G H
  have he : evolve A G - evolve A H = evolve A (G - H) := by
    ext u v
    simp only [sub_apply,evolve_apply]
    abel
  rw [dist_eq_norm,dist_eq_norm,he,NNReal.coe_one,one_mul,evolve]
  apply (norm_add_le _ _).trans
  rw [flipNorm]
  apply (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _)).trans
  rw [flipNorm]
  nlinarith [norm_nonneg (G-H)]

theorem gram_continuous : Continuous gram := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.continuous.comp
    ((L.continuous.comp (continuous_const.clm_comp continuous_id)).clm_comp continuous_id)

theorem gram_derivative {B : SpatialEnd} (h : HasDerivAt U (U t * B) t) :
    HasDerivAt (fun s => gram (U s)) (evolve B (gram (U t))) t := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((hasDerivAt_const t flatForm).clm_comp h)
  have he := L.hasFDerivAt.comp_hasDerivAt t
    ((L.hasFDerivAt.comp_hasDerivAt t hd).clm_comp h)
  apply he.congr_deriv
  ext u v
  simp [evolve_apply,gram_apply,L,flatForm]
  rfl

theorem evolve_continuous :
    Continuous (fun p : SpatialEnd × SpatialForm => evolve p.1 p.2) := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (continuous_snd.clm_comp continuous_fst).add
    (L.continuous.comp ((L.continuous.comp continuous_snd).clm_comp continuous_fst))

private theorem evolve_right (hc : ContinuousOn A (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt G (evolve (A s) (G s)) s)
    (ht : t ∈ Ico a b) : HasDerivWithinAt G (evolve (A t) (G t)) (Ici t) t := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    have hm := Ioo_mem_nhdsGT ht.2
    have ha : a ∈ Icc a b := ⟨le_rfl,ht.2.le⟩
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (show DifferentiableOn ℝ G (Ioo a b) from fun s hs =>
        (hd s hs).differentiableAt.differentiableWithinAt)
      ((hg a ha).mono Ioo_subset_Icc_self) hm
    have he := evolve_continuous.comp_continuousOn (hc.prodMk hg)
    apply ((he a ha).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset hm Ioo_subset_Icc_self))).congr'
    filter_upwards [hm] with s hs using (hd s hs).deriv.symm
  · exact (hd t ⟨h,ht.2⟩).hasDerivWithinAt

theorem preserved (hab : a ≤ b) (hc : ContinuousOn A (Icc a b))
    (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ 1 / 2)
    (hu : ContinuousOn U (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt U (U s * A s) s)
    (he : ∀ s ∈ Ioo a b, HasDerivAt G (evolve (A s) (G s)) s)
    (ha : gram (U a) = G a) : gram (U b) = G b := by
  have hf : ContinuousOn (fun s => gram (U s)) (Icc a b) := gram_continuous.comp_continuousOn hu
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ)
    (v:=fun s => evolve (A s))
    (fun s hs => (evolve_lipschitz (hb s (Ico_subset_Icc_self hs))).lipschitzOnWith)
    hf (fun _ hs => evolve_right hc hf (fun t ht => gram_derivative (hd t ht)) hs)
    (fun _ _ => mem_univ _) hg (fun _ hs => evolve_right hc hg he hs)
    (fun _ _ => mem_univ _) ha (show b ∈ Icc a b from ⟨hab,le_rfl⟩)

end StationaryEnds.Completion.Frame
