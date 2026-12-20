module

public import StationaryEnds.RiemannianAppendix.AnnularRigidity

/-!
# Recursive alignment and the atlas

The dyadic atlas used by the interpolation formula is now a construction.
We discard finitely many inner charts, choose the initial frame, and
rotate subsequent charts by the inverse of the orthogonal approximation
to their coordinate change.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace ShellChain

variable (A : ShellChain)

theorem S_add (n j : ℕ) : A.S (n+j) = 2 ^ j * A.S n := by
  simp only [S, pow_add]
  ring

/-- Ignore `n` initial scales. -/
def drop (n : ℕ) : ShellChain where
  r := A.r
  continuous_r := A.continuous_r
  proper_r := A.proper_r
  S₀ := A.S n
  hS₀ := A.S_pos n
  e := fun j => A.e (n+j)
  ε := fun j => A.ε (n+j)
  small := fun _ => A.small _
  nonneg := fun _ => A.nonneg _
  limit := A.limit.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id)
  radial := fun j => by rw [← A.S_add]; exact A.radial_at _
  bridge := fun j => by rw [← A.S_add]; exact A.bridge _

theorem S_drop (n j : ℕ) : (A.drop n).S j = A.S (n+j) := (A.S_add n j).symm

theorem Smooth.drop {A : ShellChain} {g : E3 → Bil3} {σ : ℕ → ℝ} (h : A.Smooth g σ)
    (n : ℕ) : (A.drop n).Smooth g (fun j => σ (n+j)) where
  charts := fun j => by rw [A.S_drop]; exact h.charts _
  limit := h.limit.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id)

end ShellChain

/-- A smooth chain with the initial scales discarded and orthogonal
approximations chosen. -/
structure AlignedChain (g : E3 → Bil3) where
  A : ShellChain
  σ : ℕ → ℝ
  smooth : A.Smooth g σ
  O : ℕ → Ortho3
  d : ℕ → ℝ
  η : ℕ → ℝ
  fits : A.FitsRotations O d η
  bands : ∀ j x, 1 ≤ A.r x / A.S j → A.r x / A.S j ≤ 5 / 2 →
    x ∈ (A.e j).F.target ∧ (3 / 2 ≤ A.r x / A.S j → x ∈ (A.e (j+1)).F.target)

/-- No atlas or transition estimates are assumed. -/
theorem ShellChain.Smooth.align {A : ShellChain} {g : E3 → Bil3} {σ : ℕ → ℝ}
    (h : A.Smooth g σ) : ∃ (B : AlignedChain g) (n : ℕ), B.A = A.drop n := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp A.bands
  obtain ⟨O,d,η,hO⟩ := (h.drop n).fits_rotations
  have hbands : ∀ j x, 1 ≤ (A.drop n).r x / (A.drop n).S j →
      (A.drop n).r x / (A.drop n).S j ≤ 5 / 2 →
      x ∈ ((A.drop n).e j).F.target ∧
      (3 / 2 ≤ (A.drop n).r x / (A.drop n).S j → x ∈ ((A.drop n).e (j+1)).F.target) := by
    intro j x
    rw [A.S_drop]
    exact hn (n+j) (Nat.le_add_right _ _) x
  exact ⟨⟨A.drop n,_,h.drop n,O,d,η,hO,hbands⟩,n,rfl⟩

namespace AlignedChain

variable {g : E3 → Bil3} (B : AlignedChain g)

/-- Orthogonal frame of the `j`-th chart in the initial coordinates. -/
def Q : ℕ → Ortho3
  | 0 => LinearIsometryEquiv.refl ℝ E3
  | j+1 => (B.O j).symm.trans (Q j)

theorem Q_succ (j : ℕ) (v : E3) : B.Q (j+1) (B.O j v) = B.Q j v := by
  rw [Q]
  change B.Q j ((B.O j).symm (B.O j v)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

def z (j : ℕ) (x : E3) : E3 := B.Q j ((B.A.e j).F.symm x)

theorem norm_z (j : ℕ) (x : E3) : ‖B.z j x‖ = ‖(B.A.e j).F.symm x‖ :=
  (B.Q j).norm_map _

theorem ratio_bounds (j : ℕ) {x : E3} (h1 : 3 / 2 ≤ B.A.r x / B.A.S j)
    (h2 : B.A.r x / B.A.S j ≤ 5 / 2) :
    29 / 20 ≤ ‖(B.A.e j).F.symm x‖ ∧ ‖(B.A.e j).F.symm x‖ ≤ 3 := by
  have hx := (B.bands j x (by linarith) h2).1
  have hr := abs_le.mp ((B.A.radial_at j x hx).trans (B.A.small j))
  constructor <;> linarith

theorem transition (j : ℕ) (x : E3) (h1 : 3 / 2 ≤ B.A.r x / B.A.S j)
    (h2 : B.A.r x / B.A.S j ≤ 5 / 2) :
    ‖B.A.S j • B.z j x - B.A.S (j+1) • B.z (j+1) x‖ ≤ B.η j * B.A.S j := by
  have hx := (B.bands j x (by linarith) h2).1
  obtain ⟨hl,hu⟩ := B.ratio_bounds j h1 h2
  let u := (B.A.e j).F.symm x
  have he : B.Q (j+1) (B.A.T j u) = (2:ℝ) • B.z (j+1) x := by
    change B.Q (j+1) ((2:ℝ) • (B.A.e (j+1)).F.symm ((B.A.e j).F u)) = _
    rw [(B.A.e j).F.right_inv hx, map_smul]
    rfl
  have hv : B.z j x = B.Q (j+1) (B.O j u) := (B.Q_succ j u).symm
  rw [B.A.S_succ, mul_comm 2, mul_smul, ← he, hv, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_of_nonneg (B.A.S_pos j).le, LinearIsometryEquiv.norm_map, norm_sub_rev, mul_comm]
  exact mul_le_mul_of_nonneg_right (B.fits.zero j u hl hu) (B.A.S_pos j).le

def atlas : DyadicAnnularAtlas E3 where
  r := B.A.r
  S₀ := B.A.S₀
  z := B.z
  W := fun j => (B.A.e j).F.target
  ε := B.A.ε
  δ := B.η
  embedded := fun j => (B.Q j).toHomeomorph.isOpenEmbedding.comp
    (B.A.e j).F.symm.isOpenEmbedding_restrict
  open_domain := fun j => (B.A.e j).F.open_target
  continuous_r := B.A.continuous_r
  S₀_pos := B.A.hS₀
  ε_nonneg := B.A.nonneg
  δ_nonneg := B.fits.η_nonneg
  ε_tendsto := B.A.limit
  δ_tendsto := B.fits.η_limit
  radial := fun j x hx => by rw [B.norm_z]; exact B.A.radial j x hx
  cover := fun j x h1 h2 => (B.bands j x h1 h2).1
  overlap := fun j x h1 h2 => (B.bands j x (le_trans (by norm_num) h1) h2).2 h1
  transition := B.transition

end AlignedChain

end StationaryEnds.RiemannianAppendix
