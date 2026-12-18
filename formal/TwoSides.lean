import Neighbors

/- Putting a removed vertex on the cheaper side saves the parity term. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace GreedyCut
variable {x : α} {A S : Finset α}

def same (T A : Finset α) : ℕ := if T ⊆ A ∨ Disjoint T A then 1 else 0

theorem internal_sum (F : Family α) (A : Finset α) :
    (internalEdges F A).card = ∑ T ∈ F, same T A := by
  simp only [internalEdges,card_filter,same]

theorem same_split (e : T.card = 2) (nx : x ∉ A) :
    same T A + same T (insert x A) =
      (if x ∉ T then 2 * same T A else 0) + (if x ∈ T then 1 else 0) := by
  by_cases z : x ∈ T
  · have one : (T.erase x).card = 1 := by rw [card_erase_of_mem z,e]
    obtain ⟨y,h⟩ := card_eq_one.mp one
    have d : y ≠ x := by
      have := notMem_erase x T
      rw [h] at this
      exact Ne.symm (by simpa using this)
    have t : T = {x,y} := by rw [← h, insert_erase z]
    rw [t]
    by_cases p : y ∈ A <;>
      simp [same,insert_subset_iff,disjoint_insert_left,nx,d,p]
  have s : T ⊆ insert x A ↔ T ⊆ A := by
    refine ⟨?_,fun a => a.trans (subset_insert _ _)⟩
    intro w y t
    exact (mem_insert.mp (w t)).resolve_left (fun f => z (f ▸ t))
  have g : Disjoint T (insert x A) ↔ Disjoint T A := by
    rw [disjoint_insert_right];simp [z]
  simp [same,g,s,z]
  split <;> decide

theorem split (sz : Uniform 2 F) (nx : x ∉ A) :
    (internalEdges F A).card + (internalEdges F (insert x A)).card =
    2 * (internalEdges (removePoint x F) A).card + deg F x := by
  have d : deg F x = (F.filter fun T => x ∈ T).card := by
    have a := removePoint_card sz x
    have b := card_filter_add_card_filter_not (s:=F) (fun T => x ∈ T)
    unfold removePoint at a
    omega
  rw [d,internal_sum,internal_sum,internal_sum,removePoint,sum_filter,card_filter,
      mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun T t => ?_
  simpa only [mul_ite,mul_zero] using same_split (sz T t) nx

theorem extend_cut (sz : Uniform 2 F) (nx : x ∉ A) :
    ∃ B, (B = A ∨ B = insert x A) ∧
      2 * (internalEdges F B).card + deg F x % 2 ≤
        2 * (internalEdges (removePoint x F) A).card + deg F x := by
  have b := split sz nx
  by_cases h : (internalEdges F A).card ≤ (internalEdges F (insert x A)).card
  · exact ⟨A,Or.inl rfl,by omega⟩
  exact ⟨insert x A,Or.inr rfl,by omega⟩

end GreedyCut

end Sauer.Links
