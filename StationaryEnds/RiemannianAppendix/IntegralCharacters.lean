module

public import StationaryEnds.RiemannianAppendix.PhaseGluing
public import StationaryEnds.RiemannianAppendix.IntrinsicSlopes

/-!
# Integral circle maps subject to boundary conditions

A linear functional that annihilates the kernel of the combined
piece and boundary maps descends to the image and extends linearly.
Clearing denominators simultaneously produces a genuine integral
circle map on the piece, with restrictions matching integral multiples
of all the prescribed side characters.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

namespace Character

theorem factor {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] ℚ) (h : ∀ v, f v = 0 → g v = 0) :
    ∃ l : W →ₗ[ℚ] ℚ, ∀ v, l (f v) = g v := by
  obtain ⟨k,hk⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := (g.comp k).exists_extend
  refine ⟨l,fun v => ?_⟩
  have h₁ : f (k (f.rangeRestrict v)) = f v := congrArg Subtype.val
    (LinearMap.congr_fun hk (f.rangeRestrict v))
  have h₂ := h (k (f.rangeRestrict v) - v) (by rw [map_sub,h₁,sub_self])
  rw [map_sub,sub_eq_zero] at h₂
  exact (LinearMap.congr_fun hl (f.rangeRestrict v)).trans h₂

abbrev Dual := Slope →ₗ[ℚ] ℚ

variable (P : Piece) (i : Fin P.n) (p : Dual) (M : Fin P.n → Slope →ₗ[ℚ] Slope)

theorem prescribe
    (h : ∀ w, P.π w = 0 → (∀ j, M j (w j) = 0) → w i = 0) :
    ∃ (l : (Fin P.n → ℚ) →ₗ[ℚ] ℚ) (c : Fin P.n → ℚ),
      (∀ v, M i v = 0 → l (P.π (Pi.single i v)) = p v) ∧
      ∀ j ≠ i, ∀ v, (M j v).2 = 0 → l (P.π (Pi.single j v)) = c j * (M j v).1 := by
  let N : (Fin P.n → Slope) →ₗ[ℚ] (Fin P.n → Slope) :=
    LinearMap.pi (fun j => (M j).comp (LinearMap.proj j))
  obtain ⟨L,hL⟩ := factor (P.π.prod N) (p.comp (LinearMap.proj i)) (by
    intro w hw
    have h₁ : P.π w = 0 := congrArg Prod.fst hw
    have h₂ : N w = 0 := congrArg Prod.snd hw
    change p (w i) = 0
    rw [h w h₁ (fun j => congrFun h₂ j),map_zero])
  let l := L.comp (LinearMap.inl ℚ (Fin P.n → ℚ) (Fin P.n → Slope))
  let k := L.comp (LinearMap.inr ℚ (Fin P.n → ℚ) (Fin P.n → Slope))
  have he (w) : l (P.π w) + k (N w) = p (w i) := by
    change L (P.π w,0) + L (0,N w) = _
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact hL w
  have hn (j : Fin P.n) (v : Slope) : N (Pi.single j v) = Pi.single j (M j v) := by
    funext t
    change M t ((Pi.single j v : Fin P.n → Slope) t) = _
    by_cases ht : t = j
    · subst t
      simp
    simp [Pi.single_eq_of_ne ht]
  refine ⟨l,fun j => -k (Pi.single j horizontal),?_,?_⟩
  · intro v hv
    simpa only [hn,hv,Pi.single_zero,map_zero,add_zero,Pi.single_eq_same] using he (Pi.single i v)
  intro j hj v hv
  have hm : M j v = (M j v).1 • horizontal := by ext <;> simp [horizontal,hv]
  have hh := he (Pi.single j v)
  rw [hn,hm,Pi.single_smul',map_smul,smul_eq_mul,Pi.single_eq_of_ne hj.symm,map_zero] at hh
  linarith

theorem common_den {n : ℕ} (q : Fin n → ℚ) :
    ∃ (d : ℤ) (a : Fin n → ℤ), d ≠ 0 ∧ ∀ i, (a i : ℚ) = d * q i := by
  let m := ∏ i, (q i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hd (i) : (q i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose b hb using hd
  refine ⟨m,fun i => (q i).num * b i,by positivity,fun i => ?_⟩
  rw [hb i]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

theorem denominators {n : ℕ} (l : (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : Fin n → ℚ) :
    ∃ (d : ℤ) (a b : Fin n → ℤ), d ≠ 0 ∧
      (∀ v, (d:ℚ) * l v = ∑ i, (a i : ℚ) * v i) ∧ ∀ j, (b j : ℚ) = d * c j := by
  obtain ⟨m,a,hm,ha⟩ := common_den (fun i => l (Pi.single i 1))
  obtain ⟨k,b,hk,hb⟩ := common_den c
  refine ⟨k*m,fun i => k*a i,fun j => m*b j,mul_ne_zero hk hm,?_,fun j => ?_⟩
  · intro v
    have he : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℚ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [he]
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,Int.cast_mul,Int.cast_mul,ha]
    ring
  rw [Int.cast_mul,Int.cast_mul,hb]
  ring

end Character

variable {Y : Piece} {K c : ℝ}

namespace Body

variable (G : Body Y K)

def combination (a : Fin Y.n → ℤ) : C(G.X,Circle) := ∑ i, a i • G.periods i

theorem combination_period (a : Fin Y.n → ℤ) (γ : RectLoop G.X) :
    (winding (G.combination a) γ : ℚ) = ∑ i, (a i : ℚ) * G.periods.cls γ i := by
  change ((evaluation γ (∑ i, a i • G.periods i) : ℤ) : ℚ) = _
  simp only [map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (winding (a i • G.periods i) γ : ℚ) = _
  rw [winding_mul,Int.cast_mul]
  rfl

open Character

/-- Integer realization of a rational extension with side constraints. -/
theorem realize (i : Fin Y.n) (p : Dual) (M : Fin Y.n → Slope →ₗ[ℚ] Slope)
    (h : ∀ w, Y.π w = 0 → (∀ j, M j (w j) = 0) → w i = 0) :
    ∃ (f : C(G.X,Circle)) (d : ℤ) (b : Fin Y.n → ℤ), d ≠ 0 ∧
      (∀ γ, M i ((G.torus i).cls γ) = 0 →
        (winding f ((G.collar i).includeLoop γ) : ℚ) = d * p ((G.torus i).cls γ)) ∧
      ∀ j ≠ i, ∀ γ, (M j ((G.torus j).cls γ)).2 = 0 →
        (winding f ((G.collar j).includeLoop γ) : ℚ) = b j * (M j ((G.torus j).cls γ)).1 := by
  obtain ⟨l,c,h₁,h₂⟩ := prescribe Y i p M h
  obtain ⟨d,a,b,hd,ha,hb⟩ := denominators l c
  refine ⟨G.combination a,d,b,hd,fun γ hγ => ?_,fun j hj γ hγ => ?_⟩
  · rw [G.combination_period,← ha,← G.inclusion,h₁ _ hγ]
  rw [G.combination_period,← ha,← G.inclusion,h₂ j hj _ hγ,hb,mul_assoc]

end Body
namespace Carried

open Character

variable {G : Body Y K} (E : Carried G c)

/-- With the side characters fixed up to rational scale, the only
residual constraint at the incoming face is the indicated transverse
coefficient. -/
theorem realize (i : Fin Y.n) (p : Dual) (m : Fin Y.n → Dual) (A : Set (Fin Y.n))
    (hi : i ∉ A) (hm : ∀ j ∈ A, m j (E.v j) ≠ 0) (q : Dual)
    (hq : ∀ w, Y.π w = 0 → q (w i) = 0 → (∀ j ≠ i, j ∉ A → w j = 0) →
      pair (E.v i) (w i) = 0) :
    ∃ (f : C(G.X,Circle)) (d : ℤ) (b : Fin Y.n → ℤ), d ≠ 0 ∧
      (∀ γ, q ((G.torus i).cls γ) = 0 →
        (winding f ((G.collar i).includeLoop γ) : ℚ) = d * p ((G.torus i).cls γ)) ∧
      ∀ j ∈ A, ∀ γ,
        (winding f ((G.collar j).includeLoop γ) : ℚ) = b j * m j ((G.torus j).cls γ) := by
  classical
  let M := fun j => if j = i then q.prod 0 else if j ∈ A then (m j).prod 0
    else (LinearMap.id : Slope →ₗ[ℚ] Slope)
  have hk : ∀ w, Y.π w = 0 → (∀ j, M j (w j) = 0) → w i = 0 := by
    intro w hw h
    have h₁ : q (w i) = 0 := by simpa [M] using congrArg Prod.fst (h i)
    have h₂ : ∀ j ≠ i, j ∉ A → w j = 0 := by
      intro j hj hj'
      simpa [M,hj,hj'] using h j
    refine E.attached hw i (hq w hw h₁ h₂) ?_
    intro j hj
    by_cases hj' : j ∈ A
    · exact ⟨m j,hm j hj',by simpa [M,hj,hj'] using congrArg Prod.fst (h j)⟩
    rw [h₂ j hj hj']
    by_cases h₃ : (E.v j).1 = 0
    · exact ⟨LinearMap.snd ℚ ℚ ℚ,fun h₄ => E.ne j (Prod.ext h₃ h₄),map_zero _⟩
    exact ⟨LinearMap.fst ℚ ℚ ℚ,h₃,map_zero _⟩
  obtain ⟨f,d,b,hd,hf,hg⟩ := G.realize i p M hk
  refine ⟨f,d,b,hd,fun γ hγ => hf _ ?_,fun j hj γ => ?_⟩
  · simp [M,hγ]
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simpa [M,hji,hj] using hg j hji γ (by simp [M,hji,hj])

/-- At a bounded branch we can detect any nonzero class parallel
to the carried line. -/
theorem branch (i : Fin Y.n) (m : Fin Y.n → Dual)
    (hm : ∀ j ≠ i, m j (E.v j) ≠ 0)
    (γ : RectLoop (G.torus i).T) (hne : (G.torus i).cls γ ≠ 0)
    (hpair : pair (E.v i) ((G.torus i).cls γ) = 0) :
    ∃ (f : C(G.X,Circle)) (b : Fin Y.n → ℤ),
      winding f ((G.collar i).includeLoop γ) ≠ 0 ∧
      ∀ j ≠ i, ∀ β,
        (winding f ((G.collar j).includeLoop β) : ℚ) = b j * m j ((G.torus j).cls β) := by
  obtain ⟨p,hp⟩ : ∃ p : Dual, p ((G.torus i).cls γ) ≠ 0 := by
    by_cases h : ((G.torus i).cls γ).1 = 0
    · exact ⟨LinearMap.snd ℚ ℚ ℚ,fun h' => hne (Prod.ext h h')⟩
    exact ⟨LinearMap.fst ℚ ℚ ℚ,h⟩
  let q : Dual := (E.v i).1 • LinearMap.snd ℚ ℚ ℚ - (E.v i).2 • LinearMap.fst ℚ ℚ ℚ
  obtain ⟨f,d,b,hd,hf,hg⟩ := E.realize i p m {j | j ≠ i} (by simp) hm q
    (fun _ _ h _ => h)
  refine ⟨f,b,fun h => ?_,hg⟩
  have he := hf γ hpair
  rw [h,Int.cast_zero] at he
  exact mul_ne_zero (by exact_mod_cast hd : (d:ℚ) ≠ 0) hp he.symm

/-- With a second face left free, every incoming character extends
after a nonzero integer multiplication. -/
theorem trunk_map (i o : Fin Y.n) (hne : o ≠ i) (p : Dual) (m : Fin Y.n → Dual)
    (hm : ∀ j, j ≠ i → j ≠ o → m j (E.v j) ≠ 0) :
    ∃ (f : C(G.X,Circle)) (d : ℤ) (b : Fin Y.n → ℤ), d ≠ 0 ∧
      (∀ γ, (winding f ((G.collar i).includeLoop γ) : ℚ) = d * p ((G.torus i).cls γ)) ∧
      ∀ j, j ≠ i → j ≠ o → ∀ γ,
        (winding f ((G.collar j).includeLoop γ) : ℚ) = b j * m j ((G.torus j).cls γ) := by
  obtain ⟨f,d,b,hd,hf,hg⟩ := E.realize i p m {j | j ≠ i ∧ j ≠ o} (by simp)
    (fun j h => hm j h.1 h.2) 0 (by
      intro w hw _ h
      rw [E.same hw i o,h o hne (by simp)]
      simp [pair])
  exact ⟨f,d,b,hd,fun γ => hf γ rfl,fun j hj hj' => hg j ⟨hj,hj'⟩⟩

end Carried

end Cut

end StationaryEnds.RiemannianAppendix
