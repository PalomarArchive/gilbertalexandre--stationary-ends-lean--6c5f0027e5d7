module

public import StationaryEnds.Completion.NestedBallContraction
public import StationaryEnds.Completion.DirichletBall

/-!
# Finite Hölder calculus for the coupled contraction

Proves the product, differentiation, radial average and completeness estimates
on finite Cʲ,μ spaces, without a smoothness assumption on competitors.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


abbrev Scalar := R3 → ℝ
abbrev Fields (ι : Type) := ι → Scalar
noncomputable abbrev B : Set R3 := ball 0 1

variable {u v : Scalar} {j n : ℕ} {μ : ℝ}

theorem regular_dd (hu : ContDiffOn ℝ (n+1 : ℕ) u B) (a : Fin 3) :
    ContDiffOn ℝ n (dd a u) B :=
  (hu.fderiv_of_isOpen isOpen_ball (m := n) (by simp)).clm_apply contDiffOn_const

theorem regular_ddl (hu : ContDiffOn ℝ n u B) (l : List (Fin 3)) (hl : j + l.length ≤ n) :
    ContDiffOn ℝ j (ddl l u) B := by
  induction l generalizing j with
  | nil => exact hu.of_le (by simpa using hl)
  | cons i l ih => exact regular_dd (ih (j := j + 1) (by simp at hl; omega)) i

theorem diff_ddl (hu : ContDiffOn ℝ n u B) {l : List (Fin 3)} (hl : l.length < n)
    {x : R3} (hx : x ∈ B) : DifferentiableAt ℝ (ddl l u) x := by
  have h := regular_ddl (j := 1) hu l (by omega)
  exact (h.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

theorem ddl_sub (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) (l : List (Fin 3))
    (hl : l.length ≤ n) : EqOn (ddl l (u-v)) (ddl l u - ddl l v) B := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    simp only [List.length_cons] at hl
    simp only [ddl_cons, Pi.sub_apply]
    rw [dd_eqOn isOpen_ball (ih (by omega)) i hx]
    simp only [dd, fderiv_sub (diff_ddl hu (l := l) (by omega) hx)
      (diff_ddl hv (l := l) (by omega) hx), sub_apply]

theorem ddl_add (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) (l : List (Fin 3))
    (hl : l.length ≤ n) : EqOn (ddl l (u+v)) (ddl l u + ddl l v) B := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    simp only [List.length_cons] at hl
    simp only [ddl_cons, Pi.add_apply]
    rw [dd_eqOn isOpen_ball (ih (by omega)) i hx]
    simp only [dd, fderiv_add (diff_ddl hu (l := l) (by omega) hx)
      (diff_ddl hv (l := l) (by omega) hx), add_apply]

theorem cj_add (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) :
    cjNorm μ n B (u+v) ≤ cjNorm μ n B u + cjNorm μ n B v :=
  cjNorm_le fun l hl => by
    rw [c0N_congr (ddl_add hu hv l hl)]
    exact c0N_add_le.trans (add_le_add (c0N_le_cjNorm hl) (c0N_le_cjNorm hl))

theorem cj_sub (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) :
    cjNorm μ n B (u-v) ≤ cjNorm μ n B u + cjNorm μ n B v :=
  cjNorm_le fun l hl => by
    rw [c0N_congr (ddl_sub hu hv l hl)]
    exact c0N_sub_le.trans (add_le_add (c0N_le_cjNorm hl) (c0N_le_cjNorm hl))

theorem cj_dd (a : Fin 3) : cjNorm μ n B (dd a u) ≤ cjNorm μ (n+1) B u :=
  cjNorm_le fun l hl => by
    rw [← ddl_concat_eq]
    exact c0N_le_cjNorm (by simp; omega)

theorem cj_sub_comm (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) :
    cjNorm μ n B (u-v) = cjNorm μ n B (v-u) := by
  unfold cjNorm
  refine iSup_congr fun l => iSup_congr fun hl => ?_
  have e : EqOn (ddl l (v-u)) (fun x => -1 * ddl l (u-v) x) B := fun x hx => by
    dsimp only
    rw [ddl_sub hu hv l hl hx, ddl_sub hv hu l hl hx]
    simp only [Pi.sub_apply]
    ring
  rw [c0N_congr e, c0N_const_mul]
  simp

theorem cj_mul (hu : ContDiffOn ℝ n u B) (hv : ContDiffOn ℝ n v B) :
    cjNorm μ n B (u*v) ≤ 2 ^ n * (cjNorm μ n B u * cjNorm μ n B v) := by
  induction n generalizing u v with
  | zero =>
    simp only [pow_zero, one_mul, cjNorm_zero_order_eq]
    exact c0N_mul_le
  | succ n ih =>
    have hu' : ContDiffOn ℝ n u B := hu.of_le (by simp)
    have hv' : ContDiffOn ℝ n v B := hv.of_le (by simp)
    have hmun : cjNorm μ n B u ≤ cjNorm μ (n+1) B u := cjNorm_mono_j (by omega)
    have hmvn : cjNorm μ n B v ≤ cjNorm μ (n+1) B v := cjNorm_mono_j (by omega)
    refine cjNorm_le fun l hl => ?_
    rcases List.eq_nil_or_concat l with h | ⟨l', k, h⟩
    · subst l
      have h0 := c0N_mul_le (u := u) (v := v) (μ := μ) (S := B)
      exact h0.trans ((mul_le_mul' (c0N_le_cjNorm (l := []) (by simp))
        (c0N_le_cjNorm (l := []) (by simp))).trans
          (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))))
    subst l
    rw [List.concat_eq_append, ddl_concat_eq]
    have h1 : EqOn (dd k (u*v)) (u * dd k v + dd k u * v) B :=
      fun _ hx => dd_mul (diff_ddl hu (l := []) (by simp) hx)
        (diff_ddl hv (l := []) (by simp) hx) k
    have hl' : l'.length ≤ n := by simpa using hl
    refine (c0N_le_cjNorm hl').trans ?_
    rw [cjNorm_congr isOpen_ball subset_rfl h1]
    have hdu := regular_dd hu k
    have hdv := regular_dd hv k
    refine (cj_add (hu'.mul hdv) (hdu.mul hv')).trans ?_
    have hA := (ih hu' hdv).trans
      (mul_le_mul' le_rfl (mul_le_mul' hmun (cj_dd k)))
    have hB := (ih hdu hv').trans
      (mul_le_mul' le_rfl (mul_le_mul' (cj_dd k) hmvn))
    exact (add_le_add hA hB).trans_eq (by rw [pow_succ]; ring)

theorem c0_rad (hμ : 0 ≤ μ) (hu : ContinuousOn u B) (c : ℕ) :
    c0N μ B (radAvg c u) ≤ c0N μ B u :=
  c0N_ball_le fun _ hr =>
    (add_le_add supN_radAvg_le (holN_radAvg_continuous hμ hu hr.2)).trans
      (c0N_mono (closedBall_subset_ball hr.2))

theorem cj_rad (hμ : 0 ≤ μ) (hu : ContDiffOn ℝ 1 u B) {c : ℕ} (hc : 1 ≤ c) :
    cjNorm μ 1 B (radAvg c u) ≤ cjNorm μ 1 B u := by
  refine cjNorm_le fun l hl => ?_
  match l with
  | [] => exact (c0_rad hμ hu.continuousOn c).trans (c0N_le_cjNorm (l := []) (by simp))
  | [i] =>
    have he : EqOn (dd i (radAvg c u)) (radAvg (c+1) (dd i u)) B :=
      fun _ hx => Green.coord_eq (a := fun j => radAvg (c+1) (dd j u))
        (hasFDerivAt_radAvg_one hu hc hx) i
    rw [ddl_cons, ddl_nil, c0N_congr he]
    have hd : ContinuousOn (dd i u) B :=
      ((hu.fderiv_of_isOpen isOpen_ball (m := 0) (by simp)).clm_apply contDiffOn_const).continuousOn
    exact (c0_rad hμ hd _).trans (c0N_le_cjNorm (l := [i]) le_rfl)
  | _ :: _ :: _ => simp at hl

theorem regular_rad (hμ : 0 < μ) (hμ1 : μ < 1) (hu : ContDiffOn ℝ 1 u B)
    (hfin : cjNorm μ 1 B u ≠ ⊤) {c : ℕ} (hc : 1 ≤ c) :
    ContDiffOn ℝ 1 (radAvg c u) B := by
  have ha (i : Fin 3) : ContinuousOn (radAvg (c+1) (dd i u)) B := by
    have hd : ContinuousOn (dd i u) B :=
      ((hu.fderiv_of_isOpen isOpen_ball (m := 0) (by simp)).clm_apply contDiffOn_const).continuousOn
    apply (Green.source_of_cjNorm hμ hμ1 ?_).cont
    rw [cjNorm_zero_order_eq]
    exact ((c0_rad hμ.le hd _).trans (c0N_le_cjNorm (l := [i]) le_rfl)).trans_lt hfin.lt_top |>.ne
  simpa only [Nat.cast_zero, zero_add] using
    Green.coord_regular (a := fun i => radAvg (c+1) (dd i u)) (n := 0)
      (fun _ hx => hasFDerivAt_radAvg_one hu hc hx) (fun i => by simpa using ha i)

section Completeness

theorem uniform_of_cauchy {g : ℕ → Scalar} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ N k m, N ≤ k → N ≤ m → ∀ x ∈ B, |g k x - g m x| ≤ ε N) :
    TendstoUniformlyOn g (fun x => limUnder atTop (fun k => g k x)) atTop B := by
  have hp : ∀ x ∈ B, Tendsto (fun k => g k x) atTop
      (𝓝 (limUnder atTop (fun k => g k x))) := by
    intro x hx
    refine tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.1 ?_)
    refine Metric.cauchySeq_iff.2 ?_
    intro η hη
    obtain ⟨N,hN⟩ := (hε.eventually_lt_const hη).exists
    exact ⟨N, fun k hk m hm => by rw [Real.dist_eq]; exact (hc _ _ _ hk hm x hx).trans_lt hN⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨N,hN⟩ := (hε.eventually_lt_const hη).exists
  filter_upwards [eventually_ge_atTop N] with k hk x hx
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (((hp _ hx).sub tendsto_const_nhds).abs) ?_) hN
  filter_upwards [eventually_ge_atTop N] with m hm using hc N m k hm hk x hx

theorem regular_family {G : List (Fin 3) → Scalar}
    (hc : ∀ l : List (Fin 3), l.length ≤ n → ContinuousOn (G l) B)
    (hd : ∀ l : List (Fin 3), l.length < n → ∀ x ∈ B,
      HasFDerivAt (G l) (∑ i, G (i::l) x • cproj i) x) :
    ContDiffOn ℝ n (G []) B ∧
      ∀ l : List (Fin 3), l.length ≤ n → EqOn (ddl l (G [])) (G l) B := by
  have hreg : ∀ m : ℕ, ∀ l : List (Fin 3), m + l.length ≤ n → ContDiffOn ℝ m (G l) B := by
    intro m
    induction m with
    | zero =>
      intro l hl
      simpa using hc l (by omega)
    | succ m ih =>
      intro l hl
      rw [Nat.cast_succ]
      exact Green.coord_regular (a := fun i => G (i::l)) (n := m)
        (hd l (by omega)) (fun i => ih _ (by simp; omega))
  refine ⟨hreg n [] (by simp), ?_⟩
  intro l
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons i l ih =>
    intro hl x hx
    simp only [List.length_cons] at hl
    rw [ddl_cons, dd_eqOn isOpen_ball (ih (by omega)) i hx]
    exact Green.coord_eq (a := fun j => G (j::l)) (hd l (by omega) x hx) i

theorem cj_complete {g : ℕ → Scalar} (hg : ∀ k, ContDiffOn ℝ n (g k) B)
    {ε : ℕ → ℝ} (hε0 : ∀ N, 0 ≤ ε N) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ N k m, N ≤ k → N ≤ m → cjNorm μ n B (g k - g m) ≤ ENNReal.ofReal (ε N)) :
    ∃ v : Scalar, ContDiffOn ℝ n v B ∧
      ∀ N k, N ≤ k → cjNorm μ n B (g k - v) ≤ ENNReal.ofReal (2 * ε N) := by
  let G := fun (l : List (Fin 3)) (x : R3) => limUnder atTop (fun k => ddl l (g k) x)
  have hl : ∀ l : List (Fin 3), l.length ≤ n →
      TendstoLocallyUniformlyOn (fun k => ddl l (g k)) (G l) atTop B := by
    intro l hl
    refine (uniform_of_cauchy hε ?_).tendstoLocallyUniformlyOn
    intro N k m hk hm x hx
    have hs : supN B (ddl l (g k - g m)) ≤ ENNReal.ofReal (ε N) :=
      supN_le_c0N.trans ((c0N_le_cjNorm hl).trans (hc N k m hk hm))
    have h := abs_le_of_supN_le hx (hε0 N) hs
    rw [ddl_sub (hg k) (hg m) l hl hx] at h
    exact h
  have hcont (l : List (Fin 3)) (h : l.length ≤ n) : ContinuousOn (G l) B :=
    (hl l h).continuousOn (Eventually.frequently (Eventually.of_forall fun k =>
      (regular_ddl (j := 0) (hg k) l (by omega)).continuousOn))
  have hd : ∀ l : List (Fin 3), l.length < n → ∀ x ∈ B,
      HasFDerivAt (G l) (∑ i, G (i::l) x • cproj i) x := by
    intro l h x hx
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) isOpen_ball
      (f := fun k => ddl l (g k))
      (f' := fun k y => ∑ i, ddl (i::l) (g k) y • cproj i)
      (tendstoLocallyUniformlyOn_sum_cproj isOpen_ball fun i => hl (i::l) h) ?_ ?_ hx
    · intro k _ hy
      exact hasFDerivAt_dd_expand (diff_ddl (hg k) h hy)
    · exact fun _ hy => (hl l h.le).tendsto_at hy
  obtain ⟨hG, he⟩ := regular_family hcont hd
  refine ⟨G [], hG, fun N k hk => ?_⟩
  refine cjNorm_le_of_tendsto (f := fun m => g k - g m) ?_ (hε0 N)
    ((eventually_ge_atTop N).mono fun m hm => hc _ _ _ hk hm)
  intro l h x hx
  rw [ddl_sub (hg k) hG l h hx, Pi.sub_apply, he l h hx]
  exact (tendsto_const_nhds.sub ((hl l h).tendsto_at hx)).congr fun m =>
    (ddl_sub (hg k) (hg m) l h hx).symm

end Completeness

end StationaryEnds.Completion.Coupled
