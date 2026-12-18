import AtDark

/- Forcing one four-set gives an incompatible pair budget when 80 triples are missing. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def distant (U : Finset α) (F : Family α) :=
  F.filter fun T => (U ∩ T).card ≤ 2

def offWt (D : Family α) (U : Finset α) :=
  ∑ A ∈ distant U (layer α 4), wt D A

theorem charge (b : T ∈ dark D) :
    allWt D + 9 ≤ offWt D T +
       ∑ A ∈ layer α 4, (subrows (T.powersetCard 3) A).card * wt D A := by
  have t := dark_uniform D _ b
  have l : ∀ A ∈ layer α 4, wt D A + (if A = T then 9 else 0) ≤
      (if (T ∩ A).card ≤ 2 then wt D A else 0) +
       (subrows (T.powersetCard 3) A).card * wt D A := by
    intro A _
    have e : subrows (T.powersetCard 3) A = (T ∩ A).powersetCard 3 := by
      ext E
      simp [subrows,mem_powersetCard,subset_inter_iff,and_assoc,and_comm,and_left_comm]
    rw [e,card_powersetCard]
    by_cases q : A = T
    · subst A
      have u : wt D T = 3 := by rw [wt,(mem_filter.mp b).2]
      rw [inter_self,t,u]
      simp
    rw [if_neg q,add_zero]
    by_cases c : (T ∩ A).card ≤ 2
    · rw [if_pos c]
      exact Nat.le_add_right _ _
    have n : 1 ≤ (T ∩ A).card.choose 3 :=
      (Nat.choose_self 3).symm.le.trans (Nat.choose_le_choose 3 (by omega))
    exact (by simpa using Nat.mul_le_mul_right (wt D A) n :
      wt D A ≤ (T ∩ A).card.choose 3 * wt D A).trans (Nat.le_add_left _ _)
  have := sum_le_sum l
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (on_layer.mpr t)] at this
  unfold offWt distant
  rwa [sum_filter]

theorem local_excess (sz : Uniform 3 D) (b : T ∈ dark D) (w : 104 ≤ allWt D)
    (out : offWt D T ≤ 84) : 3 ≤ ∑ I ∈ T.powersetCard 2, darkEx D I := by
  have t := dark_uniform D _ b
  have l := charge b
  have u := at_dark sz b
  have k : (∑ I ∈ T.powersetCard 2, deg2 D I) ≤
      ∑ I ∈ T.powersetCard 2, (darkEx D I + 3) := by
    refine sum_le_sum ?_
    intro I _
    unfold darkEx
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_powersetCard,t,
    show Nat.choose 4 2 = 6 by decide] at k
  omega

theorem exceptional_impossible (sz : Uniform 3 D) (n : Fintype.card α = 14)
    (d : D.card = 80) (w : allWt D ≤ 110) (out : ∀ B ∈ dark D, offWt D B ≤ 84) : False := by
  have k := moment_high sz n
  have m := moment_dark sz n
  have a := dark_budget sz n (show loadPair D ≤ 13 by omega)
  have l : (∑ _B ∈ dark D, 3) ≤ ∑ B ∈ dark D, ∑ I ∈ B.powersetCard 2, darkEx D I :=
    sum_le_sum fun B b => local_excess sz b (by omega) (out B b)
  rw [sum_const,smul_eq_mul] at l
  omega

end Missing

end Sauer.Links
