module

public import StationaryEnds.RiemannianAppendix.FlatAtlasLocal

/-!
# The space of local developments

A point above a Euclidean vector is a germ of an inverse chart.
An open set contains the nearby germs of every representative of
each of its points. This makes the graph of every local branch open.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric

variable {Z : Type} [MetricSpace Z] {s : Z → ℝ} (A : FlatAtlas s)
  {f g : E3 → Z} {x : E3}

@[ext] structure Point where
  base : E3
  family : Set (E3 → Z)
  valid : ∃ f : E3 → Z, A.Develops f base ∧ family = {g | f =ᶠ[𝓝 base] g}

namespace Point

variable {A}

def of (h : A.Develops f x) : Point A :=
  ⟨x,{g | f =ᶠ[𝓝 x] g},f,h,rfl⟩

theorem of_mem (h : A.Develops f x) : f ∈ (of h).family := EventuallyEq.rfl

variable (a : Point A)

theorem representative : ∃ f, f ∈ a.family := by
  obtain ⟨f,_,he⟩ := a.valid
  exact ⟨f,by rw [he]; exact EventuallyEq.rfl⟩

theorem family_eq (h : f ∈ a.family) : a.family = {g | f =ᶠ[𝓝 a.base] g} := by
  obtain ⟨w,_,he⟩ := a.valid
  rw [he] at h ⊢
  change w =ᶠ[𝓝 a.base] f at h
  exact Set.ext fun g => ⟨fun hg => h.symm.trans hg,fun hg => h.trans hg⟩

theorem agree (hf : f ∈ a.family) (hg : g ∈ a.family) : f =ᶠ[𝓝 a.base] g := by
  rw [a.family_eq hf] at hg
  exact hg

theorem develops (hf : f ∈ a.family) : A.Develops f a.base := by
  obtain ⟨w,hw,he⟩ := a.valid
  rw [he] at hf
  exact hw.congr hf

def value : Z := a.representative.choose a.base

theorem value_eq (hf : f ∈ a.family) : a.value = f a.base :=
  (a.agree a.representative.choose_spec hf).self_of_nhds

theorem same {b : Point A} (hf : f ∈ a.family) (hg : f ∈ b.family)
    (he : a.base = b.base) : a = b := by
  apply Point.ext he
  rw [a.family_eq hf,b.family_eq hg,he]

instance : TopologicalSpace (Point A) where
  IsOpen U := ∀ a ∈ U, ∀ f ∈ a.family, ∀ᶠ y in 𝓝 a.base,
    ∀ b : Point A, b.base = y → f ∈ b.family → b ∈ U
  isOpen_univ := fun _ _ _ _ => Eventually.of_forall fun _ _ _ _ => mem_univ _
  isOpen_inter := by
    intro U V hU hV a ha f hf
    filter_upwards [hU a ha.1 f hf,hV a ha.2 f hf] with y hy hz
    exact fun b he hb => ⟨hy b he hb,hz b he hb⟩
  isOpen_sUnion := by
    intro S hS a ha f hf
    obtain ⟨U,hU,ha'⟩ := mem_sUnion.mp ha
    filter_upwards [hS U hU a ha' f hf] with y hy
    exact fun b he hb => mem_sUnion.mpr ⟨U,hU,hy b he hb⟩

variable (A)

def graph (f : E3 → Z) (V : Set E3) : Set (Point A) :=
  {a | a.base ∈ V ∧ f ∈ a.family}

variable {A} {V W : Set E3}

theorem graph_open (A : FlatAtlas s) (f : E3 → Z) (hV : IsOpen V) : IsOpen (graph A f V) := by
  intro a ha g hg
  have he : ∀ᶠ y in 𝓝 a.base, g y = f y := a.agree hg ha.2
  filter_upwards [hV.mem_nhds ha.1,he.eventually_nhds] with y hy hne
  intro b hb hgb
  refine ⟨hb ▸ hy,?_⟩
  rw [b.family_eq hgb,hb]
  exact hne

theorem base_graph_open (hV : IsOpen V) (hf : ∀ y ∈ V, A.Develops f y) (h : W ⊆ V) :
    IsOpen W ↔ IsOpen (base ⁻¹' W ∩ graph A f V) := by
  constructor
  · intro hW
    have he : base ⁻¹' W ∩ graph A f V = graph A f W :=
      Set.ext fun _ => ⟨fun hu => ⟨hu.1,hu.2.2⟩,fun hu => ⟨hu.1,h hu.1,hu.2⟩⟩
    rw [he]
    exact graph_open _ _ hW
  intro hW
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht := hf x (h hx)
  have hn := hW (of ht) ⟨hx,h hx,of_mem ht⟩ f (of_mem ht)
  filter_upwards [hV.mem_nhds (h hx),hn] with y hy hy'
  exact (hy' (of (hf y hy)) rfl (of_mem _)).1

theorem graph_inj (A : FlatAtlas s) (f : E3 → Z) (V : Set E3) :
    InjOn base (graph A f V) :=
  fun a ha _ hb he => a.same ha.2 hb.2 he

theorem graph_onto (hf : ∀ y ∈ V, A.Develops f y) :
    SurjOn base (graph A f V) V :=
  fun y hy => ⟨of (hf y hy),⟨hy,of_mem _⟩,rfl⟩

end Point

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
