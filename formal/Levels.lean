import Nineteen

/- Incidence counts between levels of the Boolean lattice. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def layer (α : Type*) [Fintype α] (k : ℕ) := (univ : Finset α).powersetCard k

omit [LinearOrder α] in
theorem on_layer : T ∈ layer α k ↔ T.card = k :=
  mem_powersetCard.trans ⟨And.right,fun p => ⟨subset_univ _,p⟩⟩

theorem layer_size (α : Type*) [Fintype α] (k : ℕ) :
    (layer α k).card = (Fintype.card α).choose k := by
  rw [layer,card_powersetCard,card_univ]

def supers (F : Family α) (T : Finset α) := F.filter fun U => T ⊆ U

def subrows (F : Family α) (T : Finset α) := F.filter fun U => U ⊆ T

theorem extensions (t : T.card = k) (h : k ≤ l) :
    (supers (layer α l) T).card = (Fintype.card α-k).choose (l-k) := by
  let W := (univ \ T).powersetCard (l-k)
  have he : supers (layer α l) T = W.image (fun U => T ∪ U) := by
    ext U
    constructor
    · intro u
      obtain ⟨v,p⟩ := mem_filter.mp u
      have c := on_layer.mp v
      refine mem_image.mpr ⟨U \ T,mem_powersetCard.mpr ⟨sdiff_subset_sdiff
        (subset_univ _) (Subset.refl _),by rw [card_sdiff_of_subset p,t,c]⟩,?_⟩
      exact union_sdiff_of_subset p
    intro u
    obtain ⟨A,a,rfl⟩ := mem_image.mp u
    obtain ⟨s,e⟩ := mem_powersetCard.mp a
    have d : Disjoint T A := disjoint_right.mpr fun _ y => (mem_sdiff.mp (s y)).2
    exact mem_filter.mpr ⟨on_layer.mpr (by rw [card_union_of_disjoint d,t,e];omega),
      subset_union_left⟩
  have inv : ∀ A ∈ W, (T ∪ A) \ T = A := by
    intro A a
    have s := (mem_powersetCard.mp a).1
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨Or.inr b,(mem_sdiff.mp (s b)).2⟩⟩
  have inj : Set.InjOn (fun X => T ∪ X) (↑W : Set (Finset α)) := by
    intro A a B b p
    exact (inv A a).symm.trans ((congrArg (· \ T) p).trans (inv B b))
  rw [he,card_image_of_injOn inj]
  simp [W,card_powersetCard,card_sdiff_of_subset (subset_univ _),t]

omit [Fintype α] in
theorem sub_count (sz : Uniform k F) (T : Finset α) :
    subrows F T = F ∩ T.powersetCard k := by
  ext A
  simp only [subrows,mem_filter,mem_inter,mem_powersetCard]
  exact ⟨fun h => ⟨h.1,h.2,sz _ h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem all_sub (T : Finset α) (k : ℕ) :
    subrows (layer α k) T = T.powersetCard k := by
  ext A
  simp [subrows,on_layer,mem_powersetCard,and_comm]

omit [Fintype α] in
theorem incidence (F H : Family α) :
    (∑ T ∈ F, (supers H T).card) = ∑ U ∈ H, (subrows F U).card := by
  simp only [supers,subrows,card_filter]
  rw [sum_comm]

theorem up_sum (u : Uniform l F) (k : ℕ) :
    (∑ T ∈ layer α k, (supers F T).card) = F.card * l.choose k := by
  rw [incidence]
  calc
    _ = ∑ _U ∈ F, l.choose k := sum_congr rfl fun U q => by
      rw [all_sub,card_powersetCard,u U q]
    _ = _ := by simp

theorem down_sum (u : Uniform k F) (h : k ≤ l) :
    (∑ T ∈ layer α l, (subrows F T).card) =
      F.card * (Fintype.card α-k).choose (l-k) := by
  rw [←incidence]
  calc
    _ = ∑ _T ∈ F, (Fintype.card α-k).choose (l-k) :=
      sum_congr rfl fun T t => extensions (u T t) h
    _ = _ := by simp

omit [Fintype α] in
theorem down_bound (u : Uniform k F) (t : T.card = l) :
    (subrows F T).card ≤ l.choose k := by
  rw [sub_count u,←t,←card_powersetCard]
  exact card_le_card inter_subset_right

theorem up_bound (u : Uniform l F) (t : T.card = k) (h : k ≤ l) :
    (supers F T).card ≤ (Fintype.card α-k).choose (l-k) := by
  rw [←extensions t h]
  apply card_le_card
  intro U x
  exact mem_filter.mpr ⟨on_layer.mpr (u _ (mem_filter.mp x).1),(mem_filter.mp x).2⟩

end Missing

end Sauer.Links
