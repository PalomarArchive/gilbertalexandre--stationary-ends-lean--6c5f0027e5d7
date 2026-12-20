module

public import StationaryEnds.RiemannianAppendix.BlowdownRoundMetric
public import StationaryEnds.RiemannianAppendix.BlowdownShell

/-!
# The Euclidean end realizes local smooth compactness

For every positive scale and point at that distance the model uses
genuine dilations and normal disks on the round sphere. Consequently
the volume test requires no restriction on centers or directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

structure Disk (x : Round) where
  K : Set E3
  center : K ∈ 𝓝 (0:E3)
  compact : IsCompact K
  inj : InjOn (chart x) K
  pos : ∀ u ∈ K, 0 < 1 + radius u

def disk (x : Round) : Disk x := by
  have hh : ∀ᶠ u in 𝓝 (0:E3), 0 < 1 + radius u :=
    ((continuous_const.add radius.continuous).tendsto _).eventually
      (lt_mem_nhds (by simp))
  let h := nhds_basis_closedBall.mem_iff.mp ((chart_left x).and hh)
  let r := h.choose
  have hr : 0 < r := h.choose_spec.1
  have hs : ∀ u ∈ closedBall (0:E3) r, invChart x (chart x u) = u ∧ 0 < 1 + radius u :=
    fun _ hu => h.choose_spec.2 hu
  refine ⟨closedBall 0 r,closedBall_mem_nhds _ hr,isCompact_closedBall _ _,?_,
    fun _ hu => (hs _ hu).2⟩
  exact LeftInvOn.injOn (show LeftInvOn (invChart x) (chart x) (closedBall 0 r)
    from fun _ hu => (hs _ hu).1)

variable {S : ℕ → ℝ} {p : ℕ → E3}

def parametrization (hS : ∀ n, 0 < S n) (x : Round) (t : ℝ) (ht : t ∈ band) :
    Parametrization (fun _ => flatMetric) S (fun n => dil (S n) ∘ normalMap t (normalDisk x))
      (H x t) where
  K := (disk x).K
  center := (disk x).center
  inj := by
    refine Eventually.of_forall fun n => ?_
    rw [dil_disk]
    intro u hu v hv he
    refine (disk x).inj hu hv ?_
    have h := congrArg (fun u : E3 => (S n*t)⁻¹ • u) he
    simpa only [Pi.smul_apply,inv_smul_smul₀ (mul_pos (hS n) (band_pos ht)).ne'] using h
  maps := by
    refine Eventually.of_forall fun n _ _ => ?_
    rw [dil_disk]
    exact (contDiff_const.smul (chart_smooth x ∞)).contDiffAt
  metric := by
    simp_rw [dil_metric (hS _)]
    have hh {E : Type} [NormedAddCommGroup E] (f : E3 → E) :
        TendstoUniformlyOn (fun _ : ℕ => f) f atTop (disk x).K := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      exact Eventually.of_forall fun _ _ _ => by simpa
    exact hh (E := Bil3) (H x t)

lemma bounded (hS : ∀ n, 0 < S n) (x : Round) {t : ℝ} (ht : t ∈ band) :
    (parametrization hS x t ht).bounded := by
  intro j
  obtain ⟨C,hC⟩ := (disk x).compact.exists_bound_of_continuousOn
    ((H_smooth x t).continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  exact ⟨C,Eventually.of_forall fun n u hu => by rw [dil_metric (hS n)]; exact hC u hu⟩

lemma radial (hS : ∀ n, 0 < S n) (x : Round) {t : ℝ} (ht : t ∈ band) :
    TendstoUniformlyOn
      (fun n u => dist (dil (S n) (normalMap t (normalDisk x) u)) 0 / S n)
      (fun u => (normalMap t (normalDisk x) u).1) atTop (parametrization hS x t ht).K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  refine Eventually.of_forall fun n u hu => ?_
  have hp := mul_pos (hS n) (band_pos ht)
  change dist (t * (1 + radius u)) (dist ((dil (S n) ∘ normalMap t (normalDisk x)) u) 0 / S n) < ε
  rw [dil_disk,dist_zero_right,Pi.smul_apply,norm_smul_of_nonneg hp.le,
    norm_chart _ ((disk x).pos _ hu),mul_assoc,mul_div_cancel_left₀ _ (hS n).ne',dist_self]
  exact he

def rays (hS : ∀ n, 0 < S n) (x : Round) :
    Rays (Homeomorph.refl E3) 0 (fun _ => flatMetric) S (fun n => dil (S n))
      (cylinder.D x) x where
  e := normalDisk x
  origin := normalDisk_zero x
  cont := continuous_normalDisk x
  normal := disk_balls x
  H := H x
  param := parametrization hS x
  bounded _ ht := bounded hS x ht
  pos t ht v hv := by
    rw [H_origin,real_inner_self_eq_norm_sq]
    exact mul_pos (pow_pos (band_pos ht) _) (pow_pos (norm_pos_iff.mpr hv) _)
  area t ht := by
    rw [H_density x (band_pos ht)]
    simp [cylinder,ray]
    ring
  gauss t _ u _ v := H_gauss x t u v
  unit v := by
    rw [H_origin,real_inner_self_eq_norm_sq,norm_transverse,one_pow,one_mul]
  variation v := by
    intro t ht
    refine ⟨t * ‖transverse v‖,0,?_,?_⟩
    · dsimp only
      rw [H_origin,real_inner_self_eq_norm_sq,mul_pow]
      simp
    simp only [H_origin,real_inner_self_eq_norm_sq,cylinder,ray]
    have hp := band_pos ht
    convert ((hasDerivAt_id' t).pow 2).mul_const (‖transverse v‖^2) using 1
    field_simp
    ring
  radius _ ht := radial hS x ht

def smoothLimit (hS : ∀ n, 0 < S n) (hp : ∀ n, ‖p n‖ = S n) :
    SmoothLimit (Homeomorph.refl E3) 0 (fun _ => flatMetric) S p where
  link := Round
  M := cylinder
  L := link
  equations := equations
  minimizing := minimizing
  arc := arc
  U n := dil (S n)
  inj := Eventually.of_forall fun n => dil_inj (hS n)
  pointed := by
    refine Eventually.of_forall fun n => ⟨(1,link.point (p n)),⟨?_,mem_univ _⟩,?_⟩
    · norm_num [radii]
    · change S n • (1:ℝ) • (link.point (p n)).val = p n
      rw [one_smul,← hp n,radial_point]
  rays := rays hS
  development _ _ hz := development hz

theorem smoothCompactness :
    SmoothCompactness volume (Homeomorph.refl E3) 0 (fun _ => flatMetric) := by
  intro a _ S p _ hp
  refine ⟨id,strictMono_id,⟨smoothLimit (p := p) (S := S) (fun n => (hp n).1) ?_⟩⟩
  intro n
  simpa using (hp n).2.1

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
