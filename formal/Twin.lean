import Levels

/- The rank-three second moment as a double count of pairs of missing triples. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def indicator (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable _) 1 0

theorem point_indicator (p : Prop) [Decidable p] : indicator p = if p then 1 else 0 := by
  by_cases h : p <;> simp [indicator,h]

theorem choose_filter {β : Type*} (A : Finset β) (p : β → Prop) [DecidablePred p] :
    ((A.filter p).card).choose 2 =
    ∑ R ∈ A.powersetCard 2, indicator (∀ X ∈ R, p X) := by
  simp only [point_indicator]
  rw [←card_powersetCard,sum_boole,Nat.cast_id]
  refine congrArg card ?_
  ext R
  simp only [mem_powersetCard,mem_filter,subset_iff]
  grind

/-- Distinct triples have a common four-set exactly when they have a common pair.
    In that event both objects are unique. -/
theorem twin (sz : Uniform 3 D) (p : M ∈ D.powersetCard 2) :
    (∑ T ∈ layer α 4, indicator (∀ X ∈ M, X ⊆ T)) =
    (∑ I ∈ layer α 2, indicator (∀ X ∈ M, I ⊆ X)) := by
  obtain ⟨inc,c⟩ := mem_powersetCard.mp p
  obtain ⟨A,B,n,rfl⟩ := card_eq_two.mp c
  have a := sz A (inc (by simp))
  have b := sz B (inc (by simp))
  have small : (A ∩ B).card < 3 := by
    by_contra! h
    exact n ((eq_of_subset_of_card_le inter_subset_left (a.le.trans h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (b.le.trans h)))
  have tot := card_union_add_card_inter A B
  have r : ((layer α 4).filter fun T => ∀ X ∈ ({A,B} : Family α), X ⊆ T) =
      supers (layer α 4) (A ∪ B) := by
    ext T
    simp [supers,union_subset_iff]
  have z : ((layer α 2).filter fun I => ∀ X ∈ ({A,B} : Family α), I ⊆ X) =
      subrows (layer α 2) (A ∩ B) := by
    ext I
    simp [subrows,subset_inter_iff]
  simp only [point_indicator]
  rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,r,z,all_sub,card_powersetCard]
  by_cases e : (A ∩ B).card = 2
  · rw [e,Nat.choose_self,extensions (show (A ∪ B).card = 4 by omega) le_rfl]
    simp
  rw [Nat.choose_eq_zero_of_lt (by omega),card_eq_zero]
  ext T
  simp only [supers,mem_filter,on_layer,notMem_empty,iff_false]
  intro h
  have := card_le_card h.2
  omega

theorem second_moment (sz : Uniform 3 D) :
    (∑ T ∈ layer α 4, (subrows D T).card.choose 2) =
    ∑ I ∈ layer α 2, (supers D I).card.choose 2 := by
  simp only [subrows,supers,choose_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro R p
  exact twin sz p

end Missing

end Sauer.Links
