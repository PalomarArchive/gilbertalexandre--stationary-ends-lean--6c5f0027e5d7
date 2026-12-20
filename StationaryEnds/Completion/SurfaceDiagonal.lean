module

public import StationaryEnds.Completion.SurfaceChord
public import StationaryEnds.Completion.SurfaceQuotients

/-!
# Second-order vanishing along the diagonal

The product rules keep track of zeros and vanishing full first
derivatives before restriction to the two copies of the surface.
Compactness then supplies uniform bounds for all chord directions.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

abbrev PairSpace := E3 × E3

variable {S : Set E3} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Joint (S : Set E3) (F : PairSpace → V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ContDiffAt ℝ 2 F (x,y)

structure Thin (S : Set E3) (F : PairSpace → V) : Prop where
  smooth : Joint S F
  vanish : ∀ x ∈ S, F (x,x) = 0

structure Short (S : Set E3) (F : PairSpace → V) : Prop extends Thin S F where
  flat : ∀ x ∈ S, HasFDerivAt F (0 : PairSpace →L[ℝ] V) (x,x)

variable {F G : PairSpace → V} {L : PairSpace → V →L[ℝ] W}

theorem Joint.flip (h : Joint S F) : Joint S (fun p => F p.swap) :=
  fun x hx y hy => (h y hy x hx).comp (x,y) (contDiffAt_snd.prodMk contDiffAt_fst)

theorem Short.flip (h : Short S F) : Short S (fun p => F p.swap) := by
  refine ⟨⟨h.smooth.flip,h.vanish⟩,fun x hx => ?_⟩
  simpa only [ContinuousLinearMap.zero_comp] using! (h.flat x hx).comp (f := Prod.swap) (x,x)
    ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.prodMk
      (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt)

theorem Short.add (h : Short S F) (k : Short S G) : Short S (fun p => F p + G p) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).add (k.smooth x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,k.vanish x hx,add_zero]
  flat := fun x hx => by simpa using (h.flat x hx).fun_add (k.flat x hx)

theorem Short.sub (h : Short S F) (k : Short S G) : Short S (fun p => F p - G p) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).sub (k.smooth x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,k.vanish x hx,sub_self]
  flat := fun x hx => by simpa using (h.flat x hx).fun_sub (k.flat x hx)

theorem Short.apply (h : Short S L) (k : Joint S F) :
    Short S (fun p => L p (F p)) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).clm_apply (k x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,zero_apply]
  flat := fun x hx => by
    simpa only [h.vanish x hx,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.flip_zero,zero_apply,add_zero] using
      (h.flat x hx).clm_apply ((k x hx x hx).differentiableAt (by simp)).hasFDerivAt

theorem Short.eval (h : Short S F) (k : Joint S L) :
    Short S (fun p => L p (F p)) where
  smooth := fun x hx y hy => (k x hx y hy).clm_apply (h.smooth x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,map_zero]
  flat := fun x hx => by
    simpa only [h.vanish x hx,ContinuousLinearMap.comp_zero,map_zero,add_zero] using
      (((k x hx x hx).differentiableAt (by simp)).hasFDerivAt.clm_apply (h.flat x hx))

theorem Thin.apply (h : Thin S L) (k : Thin S F) :
    Short S (fun p => L p (F p)) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).clm_apply (k.smooth x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,zero_apply]
  flat := fun x hx => by
    simpa only [h.vanish x hx,k.vanish x hx,ContinuousLinearMap.zero_comp,map_zero,add_zero] using
      (((h.smooth x hx x hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
        ((k.smooth x hx x hx).differentiableAt (by simp)).hasFDerivAt)

theorem Thin.pair (h : Thin S F) (k : Joint S L) :
    Thin S (fun p => L p (F p)) :=
  ⟨fun x hx y hy => (k x hx y hy).clm_apply (h.smooth x hx y hy),
    fun x hx => by rw [h.vanish x hx,map_zero]⟩

theorem Short.mul {F G : PairSpace → ℝ} (h : Short S F) (k : Joint S G) :
    Short S (fun p => F p * G p) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).mul (k x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,zero_mul]
  flat := fun x hx => by
    simpa only [h.vanish x hx,zero_smul,smul_zero,add_zero] using
      (h.flat x hx).fun_mul ((k x hx x hx).differentiableAt (by simp)).hasFDerivAt

theorem Short.lmul {F G : PairSpace → ℝ} (h : Short S F) (k : Joint S G) :
    Short S (fun p => G p * F p) := by simpa only [mul_comm] using h.mul k

theorem Short.div {F : PairSpace → ℝ} (h : Short S F) (a : ℝ) :
    Short S (fun p => F p / a) := by
  simpa only [div_eq_mul_inv] using h.mul (G := fun _ => a⁻¹) (fun _ _ _ _ => contDiffAt_const)

theorem Short.sum {ι : Type} [Fintype ι] {H : ι → PairSpace → ℝ} (h : ∀ i, Short S (H i)) :
    Short S (fun p => ∑ i, H i p) where
  smooth := fun x hx y hy => ContDiffAt.sum fun i _ => (h i).smooth x hx y hy
  vanish := fun x hx => Finset.sum_eq_zero fun i _ => (h i).vanish x hx
  flat := fun x hx => by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).flat x hx)

theorem delta_thin (S : Set E3) :
    Thin S (fun p => p.1-p.2) :=
  ⟨fun _ _ _ _ => contDiffAt_fst.sub contDiffAt_snd,fun _ _ => sub_self _⟩

theorem remainder_short {h : E3 → V} (hh : ∀ x ∈ S, ContDiffAt ℝ ∞ h x) :
    Short S (fun p => remainder h p.1 p.2) where
  smooth := by
    intro x hx y hy
    have hx' := (hh x hx).comp (f := Prod.fst) (x,y) contDiffAt_fst
    have hy' := (hh y hy).comp (f := Prod.snd) (x,y) contDiffAt_snd
    have hd := ((hh x hx).fderiv_right (m := ∞) (by simp)).comp
      (f := Prod.fst) (x,y) contDiffAt_fst
    exact ((hy'.sub hx').add (hd.clm_apply (contDiffAt_fst.sub contDiffAt_snd))).of_le (by simp)
  vanish := fun x _ => by simp [remainder]
  flat := by
    intro x hx
    have h₁ := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt (x := (x,x))
    have h₂ := (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt (x := (x,x))
    have hd := ((hh x hx).differentiableAt (by simp)).hasFDerivAt
    have hd' := (((hh x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have k := ((hd.comp (f := Prod.snd) (x,x) h₂).fun_sub
      (hd.comp (f := Prod.fst) (x,x) h₁)).fun_add
        ((hd'.comp (f := Prod.fst) (x,x) h₁).clm_apply (h₁.fun_sub h₂))
    refine k.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp

theorem Short.bounds (h : Short S F) (hs : IsCompact S) :
    ∃ A > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖F (x,y)‖ ≤ A * ‖x-y‖^2 ∧
      ‖fderiv ℝ F (x,y)‖ ≤ A * ‖x-y‖ := by
  let K := S ×ˢ S
  have hk := hs.prod hs
  obtain ⟨r,hr,hU⟩ := hk.exists_cthickening_subset_open
    (isOpen_interior (s := {p | ContDiffAt ℝ 2 F p}))
    (fun ⟨x,y⟩ hp => mem_interior_iff_mem_nhds.mpr
      ((h.smooth x hp.1 y hp.2).eventually (by simp)))
  have hu : ∀ p ∈ cthickening r K, ContDiffAt ℝ 2 F p :=
    fun _ h => interior_subset (hU h)
  have hl : LocallyLipschitzOn (cthickening r K) (fderiv ℝ F) := by
    intro z hz
    obtain ⟨L,U,hU,h⟩ := ((hu z hz).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk.cthickening
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := F) fun ⟨x,y⟩ hp =>
    (h.smooth x hp.1 y hp.2).continuousAt.continuousWithinAt
  let A := max 1 (max (L:ℝ) (M / r^2))
  have ha : 0 < A := one_pos.trans_le (le_max_left _ _)
  have hla : (L:ℝ) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A,ha,fun x hx y hy => ?_⟩
  have hm : (y,y) ∈ cthickening r K := self_subset_cthickening _ ⟨hy,hy⟩
  have hn : (x,y) ∈ cthickening r K := self_subset_cthickening _ ⟨hx,hy⟩
  have hd : ‖(x,y)-(y,y)‖ = ‖x-y‖ := by simp [Prod.norm_def]
  have hp (p) (hp : p ∈ cthickening r K) :
      ‖fderiv ℝ F p‖ ≤ A * ‖p-(y,y)‖ := by
    have hb := hL.norm_sub_le hp hm
    rw [(h.flat _ hy).fderiv,sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hla (norm_nonneg _))
  refine ⟨?_,by simpa only [hd] using hp _ hn⟩
  by_cases hh : ‖x-y‖ ≤ r
  · have hB : closedBall (y,y) ‖x-y‖ ⊆ cthickening r K := fun z hz =>
      mem_cthickening_of_dist_le _ _ _ _ (show (y,y) ∈ K from ⟨hy,hy⟩)
        ((mem_closedBall.mp hz).trans hh)
    have he := (convex_closedBall (y,y) ‖x-y‖).norm_image_sub_le_of_norm_fderiv_le
      (f := F) (C := A * ‖x-y‖)
      (fun z hz => (hu z (hB hz)).differentiableAt (by simp))
      (fun z hz => (hp z (hB hz)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hz) ha.le))
      (mem_closedBall_self (norm_nonneg _))
      (show (x,y) ∈ closedBall (y,y) ‖x-y‖ from mem_closedBall.mpr (by rw [dist_eq_norm,hd]))
    simpa only [h.vanish y hy,sub_zero,hd,mul_assoc,← sq] using he
  · have hb : M / r^2 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    exact (hM _ ⟨hx,hy⟩).trans (((div_le_iff₀ (by positivity : 0 < r^2)).mp hb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_of_not_ge hh) 2) ha.le))

theorem Short.first (h : Short S F) {x y : E3} (hx : x ∈ S) (hy : y ∈ S)
    {v : E3} (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (fun z => F (z,y)) x v‖ ≤ ‖fderiv ℝ F (x,y)‖ := by
  have hd := ((h.smooth x hx y hy).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun z => (z,y)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x))
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  change ‖fderiv ℝ F (x,y) (v,0)‖ ≤ _
  exact ((fderiv ℝ F (x,y)).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def,hv]))

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
