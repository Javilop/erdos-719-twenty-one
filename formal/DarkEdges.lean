import Moments

/- An excess budget for the complete four-sets in the complement. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

omit [Fintype α] in
theorem weighted (D F : Family α) (a b : Finset α → ℕ) :
    (∑ T ∈ D, ∑ B ∈ supers F T, a T * b B) =
    ∑ B ∈ F, ∑ T ∈ subrows D B, a T * b B := by
  simp only [subrows,supers,sum_filter]
  rw [sum_comm]

theorem on_pairs (F : Family α) (a : Finset α → ℕ) :
    (∑ B ∈ F, ∑ T ∈ B.powersetCard 2, a T) =
    ∑ T ∈ layer α 2, a T * (supers F T).card := by
  have e := weighted (layer α 2) F a (fun _ => 1)
  simp only [all_sub,mul_one,sum_const,smul_eq_mul] at e
  exact e.symm.trans (sum_congr rfl fun T _ => Nat.mul_comm _ _)

omit [Fintype α] in
theorem share (D F : Family α) (b : Finset α → ℕ) :
    (∑ T ∈ D, ∑ B ∈ supers F T, b B) =
    ∑ B ∈ F, (subrows D B).card * b B := by
  have e := weighted D F (fun _ => 1) b
  simp only [one_mul,sum_const,smul_eq_mul] at e
  exact e

theorem dark_pair (sz : Uniform 3 D) {I : Finset α} (ic : I.card = 2) :
    (supers (dark D) I).card ≤ (deg2 D I).choose 2 := by
  let f (B : Finset α) := (B \ I).image (fun x => insert x I)
  have xeq : ∀ {x y : α}, x ∉ I → insert x I = insert y I → x = y := by
    intro x y a eq
    have := mem_insert_self x I
    rw [eq] at this
    exact (mem_insert.mp this).resolve_right a
  unfold deg2
  rw [←card_powersetCard]
  apply card_le_card_of_injOn f
  · intro B b
    obtain ⟨u,i⟩ := mem_filter.mp b
    obtain ⟨c,m⟩ := (mem_dark sz).mp u
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro A a
      obtain ⟨x,h,rfl⟩ := mem_image.mp a
      obtain ⟨y,z⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨m (mem_powersetCard.mpr ⟨insert_subset y i,
        by rw [card_insert_of_notMem z,ic]⟩),subset_insert _ _⟩
    unfold f
    rw [card_image_of_injOn,card_sdiff_of_subset i,ic,c]
    intro x h y _ z
    exact xeq (mem_sdiff.mp h).2 z
  intro B b C c e
  have lift : ∀ B C : Finset α, f B = f C → B \ I ⊆ C \ I := by
    intro A Z eq x h
    have q : insert x I ∈ f A := mem_image_of_mem (fun z => insert z I) h
    rw [eq] at q
    obtain ⟨y,k,l⟩ := mem_image.mp q
    rwa [xeq (mem_sdiff.mp h).2 l.symm]
  have z := Subset.antisymm (lift B C e) (lift C B e.symm)
  exact (union_sdiff_of_subset (mem_filter.mp b).2).symm.trans
    ((congrArg (I ∪ ·) z).trans (union_sdiff_of_subset (mem_filter.mp c).2))

theorem dark_budget (sz : Uniform 3 D) (n : Fintype.card α = 14) (c : loadPair D ≤ 13) :
    5 * (∑ B ∈ dark D, ∑ I ∈ B.powersetCard 2, darkEx D I) ≤ 42*loadPair D := by
  rw [on_pairs,loadPair,mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro I h
  have ic : I.card = 2 := on_layer.mp h
  have db : deg2 D I ≤ 12 := by
    have t := up_bound sz ic (by decide : 2 ≤ 3)
    rw [n,show (14-2 : ℕ).choose (3-2) = 12 by decide] at t
    exact t
  have p : power (deg2 D I) ≤ 13 :=
    (single_le_sum (f:=fun T => power (deg2 D T)) (fun _ _ => Nat.zero_le _) h).trans c
  have a : ∀ d : Fin 13, power d.val ≤ 13 →
      5*((d.val-3)*d.val.choose 2) ≤ 42*power d.val := by decide +kernel
  exact (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ (dark_pair sz ic))).trans
    (a ⟨_,Nat.lt_succ_of_le db⟩ p)

end Missing

end Sauer.Links
