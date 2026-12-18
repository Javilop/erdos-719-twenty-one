import ChoosePoint
import TwoSides

/- Elementary cut bound by a parity bonus, including the case of thirteen points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace GreedyCut
variable {S : Finset α} {w : ℕ → ℕ} {a : ℕ}

theorem partition (ok : Allowed w a) (sz : Uniform 2 F) (ins : Inside S F) :
    ∃ B ⊆ S, a*(2*(internalEdges F B).card) + potential w F S ≤ a*F.card := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · subst S
      have e : F = ∅ := by
        ext T
        simp only [notMem_empty,iff_false]
        intro t
        have := card_le_card (ins _ t)
        rw [sz _ t,card_empty] at this
        contradiction
      simp [e,internalEdges,potential]
    obtain ⟨x,p,bound⟩ := pick sz ins ok ne
    have sub : Inside (S.erase x) (removePoint x F) := by
      intro T t y z
      obtain ⟨u,n⟩ := mem_filter.mp t
      exact mem_erase.mpr ⟨fun h => n (h ▸ z),ins _ u z⟩
    obtain ⟨A,h,c⟩ := ih (S.erase x) (erase_ssubset p)
      (fun _ z => sz _ (mem_filter.mp z).1) sub
    obtain ⟨B,hb,exp⟩ := extend_cut sz (show x ∉ A from fun t => notMem_erase _ _ (h t))
    refine ⟨B,?_,?_⟩
    · rcases hb with rfl|rfl
      · exact h.trans (erase_subset _ _)
      · exact insert_subset p (h.trans (erase_subset _ _))
    have times := Nat.mul_le_mul_left a exp
    rw [mul_add,mul_add] at times
    have cnt := congrArg (a * ·) (removePoint_card sz x)
    rw [mul_add] at cnt
    unfold removePoint at *
    omega

/-- 60 is a scaling factor. The recurrence only needs this minorant up to degree 12. -/
def bonus : ℕ → ℕ
  | 0 => 0
  | 1 | 3 | 5 => 30
  | 2 => 20
  | 4 | 12 => 24
  | 6 | 8 | 10 => 25
  | 7 => 29
  | 9 => 28
  | 11 => 27
  | _ => 0

theorem ok_bonus : Allowed bonus 60 := by
  intro d
  by_cases b : d < 13
  · have t : ∀ i : Fin 13, (i.val+1)*bonus i ≤ 60*(i.val%2) + i.val*bonus (i.val-1) := by
      decide +kernel
    exact t ⟨d,b⟩
  have z : bonus d = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ d by omega)
    rw [add_comm]; rfl
  rw [z,mul_zero]
  exact Nat.zero_le _

theorem save (sz : Uniform 2 F) (cap : (pts F).card ≤ 13)
    (mind : ∀ x ∈ pts F, 5 ≤ (Link x F).card)
    (high : ∀ B, b ≤ (internalEdges F B).card) :
    60 * (2*b) + (pts F).card * 24 ≤ 60 * F.card := by
  obtain ⟨A,_,k⟩ := partition ok_bonus sz inside_pts
  have l : (∑ _x ∈ pts F, 24) ≤ potential bonus F (pts F) := by
    refine sum_le_sum ?_
    intro x h
    have upper := card_le_card (adj_sub inside_pts (F:=F) x)
    rw [card_erase_of_mem h] at upper
    have z := mind x h
    rw [←deg_link sz] at z
    have t : ∀ i : Fin 13, 5 ≤ (i : ℕ) → 24 ≤ bonus i := by decide +kernel
    exact t ⟨deg F x,by unfold deg;omega⟩ z
  rw [sum_const,smul_eq_mul] at l
  have := high A
  omega

end GreedyCut

end Sauer.Links
