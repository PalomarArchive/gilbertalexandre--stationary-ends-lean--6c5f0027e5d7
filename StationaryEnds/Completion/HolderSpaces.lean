module

public import StationaryEnds.EllipticRegularity.Leibniz

/-!
# Hölder spaces `C^{j,μ}` on subsets of `ℝ³` and local coordinate calculus

Shared foundation for Sections 7–8 of `Stationary-Ends.tex` (`PoissonSchauder.lean`,
`NestedBallContraction.lean`). All functions live on `R3 = EuclideanSpace ℝ (Fin 3)`, and `∂_l`
is the iterated coordinate derivative `ddl l` of `EllipticRegularity`.

* Extended-real norms on a set `S`: the sup norm `supN S u = sup_S |u|`, the Hölder seminorm
  `holN μ S u = sup_{x ≠ y ∈ S} |u x - u y| / |x - y|^μ`, and the `C^{j,μ}(S)` norm
  `cjNorm μ j S u = max_{|l| ≤ j} (sup_S |∂_l u| + [∂_l u]_{μ,S})`.
* Product inequalities `supN (u v) ≤ supN u supN v`, `[u v] ≤ sup|u| [v] + [u] sup|v|`, hence
  the Banach-algebra bound `‖u v‖_{C^{j,μ}(S)} ≤ 2^j ‖u‖_{C^{j,μ}(S)} ‖v‖_{C^{j,μ}(S)}`
  (`cjNorm_mul_le`; `c₀ = 1`, `c₁ = 2`, `c₂ = 4`).
* Local calculus on an open set `U`: `ddl` commutes with sums, scalar multiples and the Leibniz
  rule on `U` for functions smooth on `U` (`ddl_mul_on`), and `∂_l` commutes with the Laplacian.
* `smooth_of_ddFamily`: a family `g l` of functions on `U` with `D(g l) = Σᵢ g (i :: l) eᵢ*` is
  smooth on `U` with `∂_l (g []) = g l`; this drives completeness and the radial averages.
-/

@[expose] public section

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal

/-! ### Sup norms and Hölder seminorms -/

section Norms

/-- The sup norm `sup_S |u|` as an extended real. -/
noncomputable def supN (S : Set R3) (u : R3 → ℝ) : ℝ≥0∞ := ⨆ x ∈ S, ENNReal.ofReal |u x|

/-- The Hölder seminorm `[u]_{μ,S} = sup_{x ≠ y ∈ S} |u x - u y| / |x - y|^μ`. -/
noncomputable def holN (μ : ℝ) (S : Set R3) (u : R3 → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (|u x - u y| / dist x y ^ μ)

/-- The `C^{0,μ}(S)` norm `sup_S |u| + [u]_{μ,S}`. -/
noncomputable def c0N (μ : ℝ) (S : Set R3) (u : R3 → ℝ) : ℝ≥0∞ := supN S u + holN μ S u

/-- The `C^{j,μ}(S)` norm `max_{|l| ≤ j} ‖∂_l u‖_{C^{0,μ}(S)}`. -/
noncomputable def cjNorm (μ : ℝ) (j : ℕ) (S : Set R3) (u : R3 → ℝ) : ℝ≥0∞ :=
  ⨆ (l : List (Fin 3)) (_ : l.length ≤ j), c0N μ S (ddl l u)

/-- Real Hölder bounds on a set. -/
def HolderOn (μ K : ℝ) (S : Set R3) (u : R3 → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * dist x y ^ μ

variable {μ : ℝ} {S T : Set R3} {u v : R3 → ℝ}

theorem le_supN {x : R3} (hx : x ∈ S) : ENNReal.ofReal |u x| ≤ supN S u :=
  le_iSup₂ (f := fun x (_ : x ∈ S) => ENNReal.ofReal |u x|) x hx

theorem supN_le {c : ℝ≥0∞} (h : ∀ x ∈ S, ENNReal.ofReal |u x| ≤ c) : supN S u ≤ c :=
  iSup₂_le h

theorem le_holN {x y : R3} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ENNReal.ofReal (|u x - u y| / dist x y ^ μ) ≤ holN μ S u := by
  unfold holN
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))

theorem holN_le {c : ℝ≥0∞}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ENNReal.ofReal (|u x - u y| / dist x y ^ μ) ≤ c) :
    holN μ S u ≤ c :=
  iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => h x hx y hy hxy

theorem supN_mono (hST : S ⊆ T) : supN S u ≤ supN T u :=
  supN_le fun _ hx => le_supN (hST hx)

theorem holN_mono (hST : S ⊆ T) : holN μ S u ≤ holN μ T u :=
  holN_le fun _ hx _ hy hxy => le_holN (hST hx) (hST hy) hxy

theorem c0N_mono (hST : S ⊆ T) : c0N μ S u ≤ c0N μ T u :=
  add_le_add (supN_mono hST) (holN_mono hST)

theorem cjNorm_mono (j : ℕ) (hST : S ⊆ T) : cjNorm μ j S u ≤ cjNorm μ j T u :=
  iSup₂_le fun l hl => le_iSup₂_of_le l hl (c0N_mono hST)

theorem c0N_le_cjNorm {j : ℕ} {l : List (Fin 3)} (hl : l.length ≤ j) :
    c0N μ S (ddl l u) ≤ cjNorm μ j S u :=
  le_iSup₂_of_le (f := fun (l : List (Fin 3)) (_ : l.length ≤ j) => c0N μ S (ddl l u)) l hl le_rfl

theorem cjNorm_le {j : ℕ} {c : ℝ≥0∞} (h : ∀ l : List (Fin 3), l.length ≤ j → c0N μ S (ddl l u) ≤ c) :
    cjNorm μ j S u ≤ c :=
  iSup₂_le h

theorem cjNorm_mono_j {j k : ℕ} (hjk : j ≤ k) : cjNorm μ j S u ≤ cjNorm μ k S u :=
  cjNorm_le fun _ hl => c0N_le_cjNorm (hl.trans hjk)

theorem supN_le_c0N : supN S u ≤ c0N μ S u := le_self_add

theorem holN_le_c0N : holN μ S u ≤ c0N μ S u := le_add_self

theorem c0N_le_cjNorm_zero : c0N μ S u ≤ cjNorm μ 0 S u :=
  c0N_le_cjNorm (l := []) (le_refl 0)

/-- Pointwise bound from a finite sup norm. -/
theorem abs_le_of_supN {x : R3} (hx : x ∈ S) (h : supN S u ≠ ⊤) : |u x| ≤ (supN S u).toReal := by
  have h1 := le_supN (u := u) hx
  exact (ENNReal.ofReal_le_iff_le_toReal h).1 h1

theorem abs_le_of_supN_le {x : R3} (hx : x ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (h : supN S u ≤ ENNReal.ofReal c) : |u x| ≤ c :=
  (ENNReal.ofReal_le_ofReal_iff hc).1 ((le_supN hx).trans h)

/-- Hölder bound from a bound on the Hölder seminorm. -/
theorem holder_of_holN_le {c : ℝ} (hc : 0 ≤ c) (h : holN μ S u ≤ ENNReal.ofReal c) :
    HolderOn μ c S u := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, abs_zero]; positivity
  have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.2 hxy) μ
  have h1 := (le_holN (u := u) (μ := μ) hx hy hxy).trans h
  rw [ENNReal.ofReal_le_ofReal_iff hc, div_le_iff₀ hd] at h1
  exact h1

/-- A real Hölder bound bounds the Hölder seminorm. -/
theorem holN_le_of_holder {c : ℝ} (h : HolderOn μ c S u) : holN μ S u ≤ ENNReal.ofReal c := by
  refine holN_le fun x hx y hy hxy => ENNReal.ofReal_le_ofReal ?_
  have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.2 hxy) _
  rw [div_le_iff₀ hd]
  exact h x hx y hy

theorem supN_le_ofReal {c : ℝ} (h : ∀ x ∈ S, |u x| ≤ c) : supN S u ≤ ENNReal.ofReal c :=
  supN_le fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

/-! #### Algebraic properties -/

theorem supN_add_le : supN S (fun x => u x + v x) ≤ supN S u + supN S v :=
  supN_le fun x hx => by
    calc ENNReal.ofReal |u x + v x| ≤ ENNReal.ofReal (|u x| + |v x|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |u x| + ENNReal.ofReal |v x| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ supN S u + supN S v := add_le_add (le_supN hx) (le_supN hx)

theorem holN_add_le : holN μ S (fun x => u x + v x) ≤ holN μ S u + holN μ S v :=
  holN_le fun x hx y hy hxy => by
    have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.2 hxy) _
    calc ENNReal.ofReal (|u x + v x - (u y + v y)| / dist x y ^ μ)
        ≤ ENNReal.ofReal (|u x - u y| / dist x y ^ μ + |v x - v y| / dist x y ^ μ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← add_div]
          gcongr
          calc |u x + v x - (u y + v y)| = |(u x - u y) + (v x - v y)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
      _ = ENNReal.ofReal (|u x - u y| / dist x y ^ μ) +
            ENNReal.ofReal (|v x - v y| / dist x y ^ μ) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ holN μ S u + holN μ S v := add_le_add (le_holN hx hy hxy) (le_holN hx hy hxy)

theorem c0N_add_le : c0N μ S (fun x => u x + v x) ≤ c0N μ S u + c0N μ S v := by
  unfold c0N
  calc supN S (fun x => u x + v x) + holN μ S (fun x => u x + v x)
      ≤ (supN S u + supN S v) + (holN μ S u + holN μ S v) := add_le_add supN_add_le holN_add_le
    _ = (supN S u + holN μ S u) + (supN S v + holN μ S v) := by ring

theorem supN_const_mul (c : ℝ) : supN S (fun x => c * u x) = ENNReal.ofReal |c| * supN S u := by
  unfold supN
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

theorem holN_const_mul (c : ℝ) :
    holN μ S (fun x => c * u x) = ENNReal.ofReal |c| * holN μ S u := by
  unfold holN
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun x => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    iSup_congr fun hxy => ?_
  have hd : 0 ≤ dist x y ^ μ := Real.rpow_nonneg dist_nonneg _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← mul_sub, abs_mul, mul_div_assoc]

theorem c0N_const_mul (c : ℝ) : c0N μ S (fun x => c * u x) = ENNReal.ofReal |c| * c0N μ S u := by
  rw [c0N, c0N, supN_const_mul, holN_const_mul, mul_add]

theorem supN_neg : supN S (fun x => -u x) = supN S u := by
  simp [supN, abs_neg]

theorem holN_neg : holN μ S (fun x => -u x) = holN μ S u := by
  unfold holN
  refine iSup_congr fun x => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    iSup_congr fun _ => ?_
  rw [show -u x - -u y = -(u x - u y) by ring, abs_neg]

theorem c0N_sub_le : c0N μ S (fun x => u x - v x) ≤ c0N μ S u + c0N μ S v := by
  have h := c0N_add_le (μ := μ) (S := S) (u := u) (v := fun x => -v x)
  simp only [← sub_eq_add_neg] at h
  refine h.trans (le_of_eq ?_)
  simp only [c0N, supN_neg, holN_neg]

theorem c0N_list_sum_le {β : Type*} (L : List β) (h : β → R3 → ℝ) :
    c0N μ S (fun x => (L.map fun b => h b x).sum) ≤ (L.map fun b => c0N μ S (h b)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simp [c0N, supN, holN]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact c0N_add_le.trans (add_le_add le_rfl ih)

/-- **Sup norm of a product.** -/
theorem supN_mul_le : supN S (fun x => u x * v x) ≤ supN S u * supN S v :=
  supN_le fun x hx => by
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (le_supN hx) (le_supN hx)

/-- **Hölder seminorm of a product**: `[u v] ≤ sup|u| [v] + [u] sup|v|`. -/
theorem holN_mul_le : holN μ S (fun x => u x * v x) ≤ supN S u * holN μ S v + holN μ S u * supN S v :=
  holN_le fun x hx y hy hxy => by
    have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.2 hxy) _
    have key : |u x * v x - u y * v y| / dist x y ^ μ ≤
        |u x| * (|v x - v y| / dist x y ^ μ) + (|u x - u y| / dist x y ^ μ) * |v y| := by
      rw [mul_div_assoc', div_mul_eq_mul_div, ← add_div]
      gcongr
      calc |u x * v x - u y * v y| = |u x * (v x - v y) + (u x - u y) * v y| := by ring_nf
        _ ≤ |u x * (v x - v y)| + |(u x - u y) * v y| := abs_add_le _ _
        _ = |u x| * |v x - v y| + |u x - u y| * |v y| := by rw [abs_mul, abs_mul]
    calc ENNReal.ofReal (|u x * v x - u y * v y| / dist x y ^ μ)
        ≤ ENNReal.ofReal (|u x| * (|v x - v y| / dist x y ^ μ) +
            (|u x - u y| / dist x y ^ μ) * |v y|) := ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal |u x| * ENNReal.ofReal (|v x - v y| / dist x y ^ μ) +
            ENNReal.ofReal (|u x - u y| / dist x y ^ μ) * ENNReal.ofReal |v y| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (by positivity)]
      _ ≤ supN S u * holN μ S v + holN μ S u * supN S v :=
          add_le_add (mul_le_mul' (le_supN hx) (le_holN hx hy hxy))
            (mul_le_mul' (le_holN hx hy hxy) (le_supN hy))

/-- **The `C^{0,μ}` algebra property** with constant one. -/
theorem c0N_mul_le : c0N μ S (fun x => u x * v x) ≤ c0N μ S u * c0N μ S v := by
  unfold c0N
  calc supN S (fun x => u x * v x) + holN μ S (fun x => u x * v x)
      ≤ supN S u * supN S v + (supN S u * holN μ S v + holN μ S u * supN S v) :=
        add_le_add supN_mul_le holN_mul_le
    _ ≤ (supN S u + holN μ S u) * (supN S v + holN μ S v) := by
        have e : (supN S u + holN μ S u) * (supN S v + holN μ S v) =
            supN S u * supN S v + (supN S u * holN μ S v + holN μ S u * supN S v) +
              holN μ S u * holN μ S v := by ring
        rw [e]
        exact le_self_add

end Norms

/-! ### Local coordinate calculus on open sets -/

section Local

variable {U : Set R3}

theorem dd_congr_nhds {f g : R3 → ℝ} {x : R3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    dd i f x = dd i g x := by
  simp only [dd, h.fderiv_eq]

theorem dd_eqOn (hU : IsOpen U) {f g : R3 → ℝ} (h : EqOn f g U) (i : Fin 3) :
    EqOn (dd i f) (dd i g) U := fun _ hx =>
  dd_congr_nhds (eventuallyEq_of_mem (hU.mem_nhds hx) h) i

theorem ddl_eqOn (hU : IsOpen U) {f g : R3 → ℝ} (h : EqOn f g U) :
    ∀ l : List (Fin 3), EqOn (ddl l f) (ddl l g) U
  | [] => h
  | i :: l => dd_eqOn hU (ddl_eqOn hU h l) i

theorem contDiffOn_dd (hU : IsOpen U) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dd i f) U :=
  (hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_ddl (hU : IsOpen U) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (ddl l f) U
  | [] => hf
  | i :: l => contDiffOn_dd hU (contDiffOn_ddl hU hf l) i

theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {f : R3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : R3} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

theorem contDiffAt_of_contDiffOn (hU : IsOpen U) {f : R3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : R3} (hx : x ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
  hf.contDiffAt (hU.mem_nhds hx)

theorem differentiableAt_ddl (hU : IsOpen U) {f : R3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (l : List (Fin 3)) {x : R3} (hx : x ∈ U) :
    DifferentiableAt ℝ (ddl l f) x :=
  differentiableAt_of_contDiffOn hU (contDiffOn_ddl hU hf l) hx

theorem ddl_add_on (hU : IsOpen U) {f g : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ l : List (Fin 3), EqOn (ddl l (fun y => f y + g y)) (fun y => ddl l f y + ddl l g y) U
  | [] => fun _ _ => rfl
  | i :: l => by
    intro x hx
    simp only [ddl_cons]
    rw [dd_eqOn hU (ddl_add_on hU hf hg l) i hx]
    exact dd_add (differentiableAt_ddl hU hf l hx) (differentiableAt_ddl hU hg l hx) i

theorem ddl_const_mul_on (hU : IsOpen U) (c : ℝ) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ l : List (Fin 3), EqOn (ddl l (fun y => c * f y)) (fun y => c * ddl l f y) U
  | [] => fun _ _ => rfl
  | i :: l => by
    intro x hx
    simp only [ddl_cons]
    rw [dd_eqOn hU (ddl_const_mul_on hU c hf l) i hx]
    simp [dd, fderiv_const_mul (differentiableAt_ddl hU hf l hx)]

theorem ddl_sub_on (hU : IsOpen U) {f g : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ l : List (Fin 3), EqOn (ddl l (fun y => f y - g y)) (fun y => ddl l f y - ddl l g y) U
  | [] => fun _ _ => rfl
  | i :: l => by
    intro x hx
    simp only [ddl_cons]
    rw [dd_eqOn hU (ddl_sub_on hU hf hg l) i hx]
    simp [dd, fderiv_fun_sub (differentiableAt_ddl hU hf l hx) (differentiableAt_ddl hU hg l hx)]

theorem differentiableAt_list_sum {β : Type*} (L : List β) (h : β → R3 → ℝ) {x : R3}
    (hh : ∀ b ∈ L, DifferentiableAt ℝ (h b) x) :
    DifferentiableAt ℝ (fun y => (L.map fun b => h b y).sum) x := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hh b List.mem_cons_self).add (ih fun c hc => hh c (List.mem_cons_of_mem b hc))

theorem dd_list_sum_at {β : Type*} (L : List β) (h : β → R3 → ℝ) {x : R3}
    (hh : ∀ b ∈ L, DifferentiableAt ℝ (h b) x) (i : Fin 3) :
    dd i (fun y => (L.map fun b => h b y).sum) x = (L.map fun b => dd i (h b) x).sum := by
  induction L with
  | nil => simp [dd]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : ∀ c ∈ L, DifferentiableAt ℝ (h c) x := fun c hc => hh c (List.mem_cons_of_mem b hc)
    rw [dd_add (hh b List.mem_cons_self) (differentiableAt_list_sum L h hL), ih hL]

/-- **The local higher-order Leibniz rule** on an open set. -/
theorem ddl_mul_on (hU : IsOpen U) {f g : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ l : List (Fin 3), EqOn (ddl l (fun y => f y * g y))
      (fun y => ((splits l).map fun p => ddl p.1 f y * ddl p.2 g y).sum) U
  | [] => fun y _ => by simp [splits]
  | a :: l => by
    intro x hx
    rw [ddl_cons, dd_eqOn hU (ddl_mul_on hU hf hg l) a hx]
    have hdiff : ∀ p ∈ splits l, DifferentiableAt ℝ (fun y => ddl p.1 f y * ddl p.2 g y) x :=
      fun p _ => (differentiableAt_ddl hU hf p.1 hx).mul (differentiableAt_ddl hU hg p.2 hx)
    rw [dd_list_sum_at (splits l) (fun p y => ddl p.1 f y * ddl p.2 g y) hdiff a]
    simp only [splits, List.map_append, List.map_map, List.sum_append, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, ddl_cons]
    rw [dd_mul (differentiableAt_ddl hU hf p.1 hx) (differentiableAt_ddl hU hg p.2 hx)]
    ring

theorem length_splits {α : Type*} : ∀ l : List α, (splits l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    simp only [splits, List.length_append, List.length_map, length_splits l, List.length_cons,
      pow_succ]
    ring

/-- Schwarz symmetry on an open set. -/
theorem dd_comm_on (hU : IsOpen U) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a i : Fin 3) :
    EqOn (dd a (dd i f)) (dd i (dd a f)) U := fun _ hx =>
  dd_comm ((contDiffAt_of_contDiffOn hU hf hx).of_le (by simp)) a i

theorem lapl_eq_three (f : R3 → ℝ) (x : R3) :
    lapl f x = dd 0 (dd 0 f) x + dd 1 (dd 1 f) x + dd 2 (dd 2 f) x := by
  simp [lapl, Fin.sum_univ_three]

theorem dd_lapl_on (hU : IsOpen U) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a : Fin 3) :
    EqOn (dd a (lapl f)) (lapl (dd a f)) U := by
  intro x hx
  have e : lapl f = fun y => (dd 0 (dd 0 f) y + dd 1 (dd 1 f) y) + dd 2 (dd 2 f) y :=
    funext (lapl_eq_three f)
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (dd i (dd i f)) x := fun i =>
    differentiableAt_ddl hU hf [i, i] hx
  rw [e, dd_add ((hd 0).fun_add (hd 1)) (hd 2), dd_add (hd 0) (hd 1), lapl_eq_three]
  have key : ∀ i : Fin 3, dd a (dd i (dd i f)) x = dd i (dd i (dd a f)) x := by
    intro i
    rw [dd_comm_on hU (contDiffOn_dd hU hf i) a i hx]
    exact dd_eqOn hU (dd_comm_on hU hf a i) i hx
  rw [key 0, key 1, key 2]

/-- `∂_l` commutes with the flat Laplacian on an open set. -/
theorem ddl_lapl_on (hU : IsOpen U) {f : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ l : List (Fin 3), EqOn (ddl l (lapl f)) (lapl (ddl l f)) U
  | [] => fun _ _ => rfl
  | a :: l => by
    intro x hx
    rw [ddl_cons, dd_eqOn hU (ddl_lapl_on hU hf l) a hx]
    exact dd_lapl_on hU (contDiffOn_ddl hU hf l) a hx

/-- The coordinate functional `v ↦ vᵢ`. -/
noncomputable def cproj (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem cproj_apply (i : Fin 3) (v : R3) : cproj i v = v i := rfl

/-- The expansion `φ = Σᵢ φ(eᵢ) eᵢ*` of a linear functional on `ℝ³`. -/
theorem clm_expand (φ : R3 →L[ℝ] ℝ) : φ = ∑ i, φ (ev i) • cproj i := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, cproj_apply,
    smul_eq_mul]
  conv_lhs => rw [ev_expand v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem hasFDerivAt_dd_expand {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (∑ i, dd i f x • cproj i) x := by
  have h := hf.hasFDerivAt
  rwa [clm_expand (fderiv ℝ f x)] at h

theorem cproj_ev (i k : Fin 3) : cproj k (ev i) = if i = k then 1 else 0 := by
  simp [ev, PiLp.single_apply, eq_comm]

/-- **Smoothness from a derivative family.** If `D(g l) = Σᵢ g (i :: l) eᵢ*` on an open set `U`
for every list `l`, then `g []` is smooth on `U` and `∂_l (g []) = g l` there. -/
theorem smooth_of_ddFamily (hU : IsOpen U) (g : List (Fin 3) → R3 → ℝ)
    (hd : ∀ l, ∀ x ∈ U, HasFDerivAt (g l) (∑ i, g (i :: l) x • cproj i) x) :
    (∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (g l) U) ∧ ∀ l, EqOn (ddl l (g [])) (g l) U := by
  have hn : ∀ n : ℕ, ∀ l, ContDiffOn ℝ n (g l) U := by
    intro n
    induction n with
    | zero =>
      intro l
      exact contDiffOn_zero.2 fun x hx => (hd l x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro l
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hd l x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hsum : ContDiffOn ℝ n (fun x => ∑ i, g (i :: l) x • cproj i) U :=
        ContDiffOn.sum fun i _ => (ih (i :: l)).smul contDiffOn_const
      exact hsum.congr fun x hx => (hd l x hx).fderiv
  refine ⟨fun l => contDiffOn_infty.2 fun n => hn n l, ?_⟩
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    rw [ddl_cons, dd_eqOn hU ih i hx]
    simp only [dd, (hd l x hx).fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, cproj_ev]
    simp

end Local

/-! ### The `C^{j,μ}` algebra property -/

section Algebra

variable {μ : ℝ} {S U : Set R3}

theorem c0N_congr {u v : R3 → ℝ} (h : EqOn u v S) : c0N μ S u = c0N μ S v := by
  unfold c0N supN holN
  congr 1
  · exact iSup_congr fun x => iSup_congr fun hx => by rw [h hx]
  · exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
      rw [h hx, h hy]

theorem cjNorm_congr {j : ℕ} (hU : IsOpen U) (hSU : S ⊆ U) {u v : R3 → ℝ} (h : EqOn u v U) :
    cjNorm μ j S u = cjNorm μ j S v := by
  unfold cjNorm
  exact iSup_congr fun l => iSup_congr fun _ => c0N_congr fun x hx => ddl_eqOn hU h l (hSU hx)

/-- **The Banach-algebra property of `C^{j,μ}(S)`**: `‖u v‖ ≤ 2^j ‖u‖ ‖v‖` for functions smooth
on an open neighbourhood of `S`. -/
theorem cjNorm_mul_le (hU : IsOpen U) (hSU : S ⊆ U) {u v : R3 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (j : ℕ) :
    cjNorm μ j S (fun x => u x * v x) ≤ 2 ^ j * (cjNorm μ j S u * cjNorm μ j S v) := by
  refine cjNorm_le fun l hl => ?_
  rw [c0N_congr fun x hx => ddl_mul_on hU hu hv l (hSU hx)]
  refine (c0N_list_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ splits l, c0N μ S (fun y => ddl p.1 u y * ddl p.2 v y) ≤
      cjNorm μ j S u * cjNorm μ j S v := by
    intro p hp
    have hlen := length_add_of_mem_splits hp
    refine c0N_mul_le.trans (mul_le_mul' (c0N_le_cjNorm ?_) (c0N_le_cjNorm ?_)) <;> omega
  have h1 := List.sum_le_length_nsmul ((splits l).map fun p =>
    c0N μ S (fun y => ddl p.1 u y * ddl p.2 v y)) (cjNorm μ j S u * cjNorm μ j S v)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hterm p hp)
  refine h1.trans ?_
  rw [List.length_map, length_splits, nsmul_eq_mul]
  push_cast
  gcongr
  norm_num

end Algebra

/-! ### Transfer of real bounds to the extended norms -/

section Transfer

variable {μ : ℝ} {S T : Set R3}

/-- If every real sup bound of `w` on `S` is inherited by `v` on `T`, then `supN T v ≤ supN S w`. -/
theorem supN_le_of_transfer {v w : R3 → ℝ}
    (h : ∀ M : ℝ, 0 ≤ M → (∀ z ∈ S, |w z| ≤ M) → ∀ x ∈ T, |v x| ≤ M) : supN T v ≤ supN S w := by
  by_cases hw : supN S w = ⊤
  · rw [hw]; exact le_top
  have hM := h (supN S w).toReal ENNReal.toReal_nonneg fun z hz => abs_le_of_supN hz hw
  refine (supN_le_ofReal hM).trans (le_of_eq ?_)
  exact ENNReal.ofReal_toReal hw

/-- If every real Hölder bound of `w` on `S` is inherited by `v` on `T`, then
`holN T v ≤ holN S w`. -/
theorem holN_le_of_transfer {v w : R3 → ℝ}
    (h : ∀ H : ℝ, 0 ≤ H → HolderOn μ H S w → HolderOn μ H T v) : holN μ T v ≤ holN μ S w := by
  by_cases hw : holN μ S w = ⊤
  · rw [hw]; exact le_top
  have hH := h (holN μ S w).toReal ENNReal.toReal_nonneg
    (holder_of_holN_le ENNReal.toReal_nonneg (le_of_eq (ENNReal.ofReal_toReal hw).symm))
  exact (holN_le_of_holder hH).trans (le_of_eq (ENNReal.ofReal_toReal hw))

end Transfer

/-! ### Radial averages `(E + c)⁻¹` on star-shaped balls -/

section Radial

open MeasureTheory

/-- The radial average `(E + c)⁻¹ v (x) = ∫₀¹ t^{c-1} v(t x) dt` (used for `c ≥ 1`). -/
noncomputable def radAvg (c : ℕ) (v : R3 → ℝ) (x : R3) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (c - 1) * v (t • x)

theorem smul_mem_ball_zero {r t : ℝ} {x : R3} (hx : x ∈ ball (0 : R3) r) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : t • x ∈ ball (0 : R3) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ < r := by rw [one_mul]; exact hx

theorem smul_mem_closedBall_zero {r t : ℝ} {x : R3} (hx : x ∈ closedBall (0 : R3) r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • x ∈ closedBall (0 : R3) r := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ ≤ r := by rw [one_mul]; exact hx

theorem norm_cproj_le (i : Fin 3) : ‖cproj i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [cproj_apply, one_mul]
  exact PiLp.norm_apply_le v i

/-- **Differentiation under the radial average**: `D (E + c)⁻¹ w = Σᵢ (E + c + 1)⁻¹ (∂ᵢ w) eᵢ*`
on the unit ball. -/
theorem hasFDerivAt_radAvg_one {w : R3 → ℝ} (hw : ContDiffOn ℝ 1 w (ball 0 1)) {c : ℕ}
    (hc : 1 ≤ c) {x : R3} (hx : x ∈ ball (0 : R3) 1) :
    HasFDerivAt (radAvg c w) (∑ i, radAvg (c + 1) (dd i w) x • cproj i) x := by
  have hB : IsOpen (ball (0 : R3) 1) := isOpen_ball
  have hdd (i : Fin 3) : ContinuousOn (dd i w) (ball (0 : R3) 1) :=
    ((hw.fderiv_of_isOpen hB (m := 0) (by simp)).clm_apply contDiffOn_const).continuousOn
  obtain ⟨ρ, hxρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 hx)
  have hKB : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hxρ.le
  -- bounds on the coordinate derivatives on the compact ball
  have hbd : ∀ i : Fin 3, ∃ M, ∀ y ∈ closedBall (0 : R3) ρ, ‖dd i w y‖ ≤ M := fun i =>
    (isCompact_closedBall 0 ρ).exists_bound_of_continuousOn
      ((hdd i).mono hKB)
  choose M hM using hbd
  have hmapsI : ∀ z ∈ ball (0 : R3) ρ, ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • z ∈ ball (0 : R3) 1 := by
    intro z hz t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hKB (ball_subset_closedBall (smul_mem_ball_zero hz ht.1 ht.2))
  have hwc : ContinuousOn w (ball 0 1) := hw.continuousOn
  have hcont : ∀ z ∈ ball (0 : R3) ρ, ∀ (g : R3 → ℝ), ContinuousOn g (ball 0 1) → ∀ k : ℕ,
      ContinuousOn (fun t : ℝ => t ^ k * g (t • z)) (Set.uIcc 0 1) := by
    intro z hz g hg k
    exact (continuous_pow k).continuousOn.mul
      (hg.comp (continuous_id.smul continuous_const).continuousOn (hmapsI z hz))
  have hBx : ball (0 : R3) ρ ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxρ)
  have hxB : x ∈ ball (0 : R3) ρ := mem_ball_zero_iff.2 hxρ
  have hIoc : ∀ t ∈ Set.uIoc (0 : ℝ) 1, t ∈ Set.uIcc (0 : ℝ) 1 := fun t ht =>
    Set.uIoc_subset_uIcc ht
  set F' : R3 → ℝ → R3 →L[ℝ] ℝ := fun z t => ∑ i, (t ^ c * dd i w (t • z)) • cproj i with hF'
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := 0) (b := 1) (F := fun z t => t ^ (c - 1) * w (t • z)) (F' := F')
    (bound := fun _ => ∑ i, M i) hBx ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · refine key.congr_fderiv ?_
    rw [hF']
    have hint : ∀ i : Fin 3, IntervalIntegrable
        (fun t : ℝ => (t ^ c * dd i w (t • x)) • cproj i) volume 0 1 :=
      fun i => ((hcont x hxB _ (hdd i) c).smul
        continuousOn_const).intervalIntegrable
    rw [intervalIntegral.integral_finsetSum fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_smul_const]
    rfl
  · filter_upwards [hBx] with z hz
    exact ((hcont z hz w hwc (c - 1)).mono (Set.uIoc_subset_uIcc)).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hcont x hxB w hwc (c - 1)).intervalIntegrable
  · refine (ContinuousOn.mono ?_ Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    exact continuousOn_finsetSum _ fun i _ =>
      (hcont x hxB _ (hdd i) c).smul continuousOn_const
  · refine Eventually.of_forall fun t ht z hz => ?_
    have ht' := hIoc t ht
    rw [Set.uIcc_of_le zero_le_one] at ht'
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    have htz : t • z ∈ closedBall (0 : R3) ρ :=
      ball_subset_closedBall (smul_mem_ball_zero hz ht'.1 ht'.2)
    have h1 : ‖t ^ c * dd i w (t • z)‖ ≤ M i := by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg ht'.1]
      calc t ^ c * ‖dd i w (t • z)‖ ≤ 1 * M i :=
            mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hM i _ htz) (norm_nonneg _) zero_le_one
        _ = M i := one_mul _
    calc ‖t ^ c * dd i w (t • z)‖ * ‖cproj i‖ ≤ M i * 1 :=
          mul_le_mul h1 (norm_cproj_le i) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = M i := mul_one _
  · refine Eventually.of_forall fun t ht z hz => ?_
    have ht' := hIoc t ht
    rw [Set.uIcc_of_le zero_le_one] at ht'
    have htz : t • z ∈ ball (0 : R3) 1 := hmapsI z hz t (by rw [Set.uIcc_of_le zero_le_one]; exact ht')
    have hd := hasFDerivAt_dd_expand ((hw.contDiffAt (hB.mem_nhds htz)).differentiableAt one_ne_zero)
    have h1 : HasFDerivAt (fun z : R3 => t • z) (t • ContinuousLinearMap.id ℝ R3) z :=
      (hasFDerivAt_id z).const_smul t
    refine ((hd.comp z h1).const_mul (t ^ (c - 1))).congr_fderiv ?_
    ext v
    have hc' : t ^ c = t ^ (c - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    simp only [hF', FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul, cproj_apply,
      ContinuousLinearMap.coe_id', id, PiLp.smul_apply,
      Finset.mul_sum, hc']
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem hasFDerivAt_radAvg {w : R3 → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) {c : ℕ}
    (hc : 1 ≤ c) {x : R3} (hx : x ∈ ball (0 : R3) 1) :
    HasFDerivAt (radAvg c w) (∑ i, radAvg (c + 1) (dd i w) x • cproj i) x :=
  hasFDerivAt_radAvg_one (hw.of_le (by simp)) hc hx

/-- **Radial averages preserve smoothness and commute with derivatives**:
`∂_l (E + c)⁻¹ w = (E + c + |l|)⁻¹ ∂_l w` on the unit ball. -/
theorem radAvg_smooth {w : R3 → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) {c : ℕ}
    (hc : 1 ≤ c) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radAvg c w) (ball 0 1) ∧
      ∀ l : List (Fin 3), EqOn (ddl l (radAvg c w)) (radAvg (c + l.length) (ddl l w)) (ball 0 1) := by
  have hB : IsOpen (ball (0 : R3) 1) := isOpen_ball
  have h := smooth_of_ddFamily hB (fun l => radAvg (c + l.length) (ddl l w)) (fun l x hx => by
    have := hasFDerivAt_radAvg (contDiffOn_ddl hB hw l) (c := c + l.length) (by omega) hx
    simpa only [List.length_cons, ddl_cons, Nat.add_assoc] using this)
  exact ⟨by simpa using h.1 [], fun l => by simpa using h.2 l⟩

/-- The radial average does not increase sup norms on centred closed balls. -/
theorem supN_radAvg_le {w : R3 → ℝ} {c : ℕ} {ρ : ℝ} :
    supN (closedBall 0 ρ) (radAvg c w) ≤ supN (closedBall 0 ρ) w := by
  refine supN_le_of_transfer fun M _ hM x hx => ?_
  unfold radAvg
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
    (f := fun t : ℝ => t ^ (c - 1) * w (t • x)) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
      calc t ^ (c - 1) * |w (t • x)| ≤ 1 * M := by
            gcongr
            · exact pow_le_one₀ ht.1.le ht.2
            · exact hM _ (smul_mem_closedBall_zero hx ht.1.le ht.2)
        _ = M := one_mul M)
  simpa using h

/-- The radial average does not increase Hölder seminorms on centred closed balls. -/
theorem holN_radAvg_continuous {μ : ℝ} (hμ : 0 ≤ μ) {w : R3 → ℝ}
    (hwc : ContinuousOn w (ball 0 1)) {c : ℕ} {ρ : ℝ} (hρ : ρ < 1) :
    holN μ (closedBall 0 ρ) (radAvg c w) ≤ holN μ (closedBall 0 ρ) w := by
  refine holN_le_of_transfer fun H hH hW x hx y hy => ?_
  have hKB : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hint : ∀ z ∈ closedBall (0 : R3) ρ,
      IntervalIntegrable (fun t : ℝ => t ^ (c - 1) * w (t • z)) volume 0 1 := by
    intro z hz
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_pow _).continuousOn.mul (hwc.comp (continuous_id.smul continuous_const).continuousOn ?_)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hKB (smul_mem_closedBall_zero hz ht.1 ht.2)
  unfold radAvg
  rw [← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := H * dist x y ^ μ)
    (f := fun t : ℝ => t ^ (c - 1) * w (t • x) - t ^ (c - 1) * w (t • y)) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [← mul_sub, norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
      have h1 := hW _ (smul_mem_closedBall_zero hx ht.1.le ht.2) _
        (smul_mem_closedBall_zero hy ht.1.le ht.2)
      have hd : dist (t • x) (t • y) ^ μ ≤ dist x y ^ μ := by
        rw [dist_smul₀, Real.norm_of_nonneg ht.1.le]
        refine Real.rpow_le_rpow (mul_nonneg ht.1.le dist_nonneg) ?_ hμ
        calc t * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
          _ = dist x y := one_mul _
      calc t ^ (c - 1) * |w (t • x) - w (t • y)| ≤ 1 * (H * dist x y ^ μ) := by
            gcongr
            · exact pow_le_one₀ ht.1.le ht.2
            · exact h1.trans (mul_le_mul_of_nonneg_left hd hH)
        _ = H * dist x y ^ μ := one_mul _)
  simpa [Real.norm_eq_abs] using h

theorem holN_radAvg_le {μ : ℝ} (hμ : 0 ≤ μ) {w : R3 → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) {c : ℕ} {ρ : ℝ} (hρ : ρ < 1) :
    holN μ (closedBall 0 ρ) (radAvg c w) ≤ holN μ (closedBall 0 ρ) w :=
  holN_radAvg_continuous hμ hw.continuousOn hρ

/-- **Radial averages have norm at most one on `C^{j,μ}(B̄_ρ)`** for every `ρ < 1`: the ball is
star-shaped, `t B̄_ρ ⊆ B̄_ρ`, and `∂_l (E + c)⁻¹ = (E + c + |l|)⁻¹ ∂_l`. -/
theorem cjNorm_radAvg_le {μ : ℝ} (hμ : 0 ≤ μ) {w : R3 → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) {c : ℕ} (hc : 1 ≤ c) {ρ : ℝ} (hρ : ρ < 1)
    (j : ℕ) : cjNorm μ j (closedBall 0 ρ) (radAvg c w) ≤ cjNorm μ j (closedBall 0 ρ) w := by
  have hKB : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  refine cjNorm_le fun l hl => ?_
  rw [c0N_congr fun x hx => (radAvg_smooth hw hc).2 l (hKB hx)]
  refine le_trans ?_ (c0N_le_cjNorm hl)
  have hwl := contDiffOn_ddl isOpen_ball hw l
  exact add_le_add supN_radAvg_le (holN_radAvg_le hμ hwl hρ)

end Radial

/-! ### Smooth limits -/

section Limits

variable {U : Set R3}

theorem tendstoLocallyUniformlyOn_sum_cproj (hU : IsOpen U) {a : ℕ → Fin 3 → R3 → ℝ}
    {b : Fin 3 → R3 → ℝ} (h : ∀ i, TendstoLocallyUniformlyOn (fun k => a k i) (b i) atTop U) :
    TendstoLocallyUniformlyOn (fun k x => ∑ i, a k i x • cproj i) (fun x => ∑ i, b i x • cproj i)
      atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  have h' : ∀ i, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, dist (b i x) (a k i x) < ε := fun i =>
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (h i) K hKU hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [h' 0 _ hε3, h' 1 _ hε3, h' 2 _ hε3] with k h0 h1 h2 x hx
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  have hb : ∀ i : Fin 3, ‖b i x • cproj i - a k i x • cproj i‖ < ε / 3 := by
    intro i
    rw [← sub_smul, norm_smul]
    have hi : dist (b i x) (a k i x) < ε / 3 := by
      fin_cases i
      · exact h0 x hx
      · exact h1 x hx
      · exact h2 x hx
    rw [Real.dist_eq] at hi
    calc ‖b i x - a k i x‖ * ‖cproj i‖ ≤ ‖b i x - a k i x‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_cproj_le i) (norm_nonneg _)
      _ < ε / 3 := by rw [mul_one, Real.norm_eq_abs]; exact hi
  calc ‖∑ i, (b i x • cproj i - a k i x • cproj i)‖
      ≤ ∑ i, ‖b i x • cproj i - a k i x • cproj i‖ := norm_sum_le _ _
    _ < ∑ _i : Fin 3, ε / 3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hb i
    _ = ε := by simp; ring

/-- **Smooth limits.** If all coordinate derivatives of smooth functions `u k` converge locally
uniformly on an open set, the limits `G l` are smooth there and `∂_l (G []) = G l`. -/
theorem smooth_limit (hU : IsOpen U) {u : ℕ → R3 → ℝ} (hu : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) U)
    (G : List (Fin 3) → R3 → ℝ)
    (hconv : ∀ l, TendstoLocallyUniformlyOn (fun k => ddl l (u k)) (G l) atTop U) :
    (∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (G l) U) ∧ ∀ l, EqOn (ddl l (G [])) (G l) U := by
  refine smooth_of_ddFamily hU G fun l x hx => ?_
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) hU
    (f := fun k => ddl l (u k)) (f' := fun k x => ∑ i, ddl (i :: l) (u k) x • cproj i)
    (tendstoLocallyUniformlyOn_sum_cproj hU fun i => hconv (i :: l)) ?_ ?_ hx
  · intro k z hz
    exact hasFDerivAt_dd_expand (differentiableAt_ddl hU (hu k) l hz)
  · intro z hz
    exact (hconv l).tendsto_at hz

end Limits

end StationaryEnds.Completion
