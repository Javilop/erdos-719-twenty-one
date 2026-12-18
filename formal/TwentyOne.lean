import Budget21
import Floors21

/- Theorem 2 at rank four. Each input is an explicit hypothesis. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem FirstFailure.small21 (h : FirstFailure F) (i : Inputs21) (cap : nup F ≤ 21) :
    (pts F).card ≤ 13 := by
  have low : UpToNine α := nine_transfer i.nine
  have ub := h.cost_limit low cap
  have b : (∑ _v ∈ pts F, 23) ≤ ∑ v ∈ pts F, tau 2 (Link v F) := by
    refine sum_le_sum ?_
    intro v p
    have d := h.costly low p
    have := d.high
    have := d.eleven i.nine i.tenRemoval
    omega
  rw [sum_const,smul_eq_mul] at b
  omega

/-- Adding the two prices vertex by vertex dispenses with the count of
    exceptional vertices. At order 13 the final contradiction is 1235 ≤ 1234. -/
theorem FirstFailure.exclude21 (h : FirstFailure F) (i : Inputs21) (cap : nup F ≤ 21) :
    False := by
  have low : UpToNine α := nine_transfer i.nine
  have lo := h.order low
  have hi := h.small21 i cap
  have price := h.cost_limit low cap
  have entry : ∀ v ∈ pts F, 70 ≤ (Link v F).card ∧
      95 ≤ (Link v F).card + tau 2 (Link v F) := by
    intro v p
    have d := h.costly low p
    have t := card_lt_card (link_strict p)
    have a := d.bound21 i (by omega)
    have b := d.eleven i.nine i.tenRemoval
    have c := d.high
    omega
  by_cases a : (pts F).card ≤ 12
  · have dense := sum_le_sum (s:=pts F) fun v p => (entry v p).1
    rw [sum_const,smul_eq_mul,link_card_sum h.sz] at dense
    obtain ⟨c,u,p⟩ := blocksTwelve_spec
    have z := cap_by_blocks (by decide) h.sz a (nup_bound.mpr cap) c (by decide) u p
    rw [show Nat.choose 12 4 = 495 by decide] at z
    omega
  have excess := sum_le_sum (s:=pts F) fun v p => (entry v p).2
  rw [sum_const,smul_eq_mul,sum_add_distrib,link_card_sum h.sz] at excess
  obtain ⟨c,u,p⟩ := blocksThirteen_spec
  have z := cap_by_blocks (by decide) h.sz hi (nup_bound.mpr cap) c (by decide) u p
  rw [show Nat.choose 13 4 = 715 by decide] at z
  omega

theorem through_twenty_one (i : Inputs21) (F : Family α) (sz : Uniform 4 F)
    (lim : Limited 21 F) : Paid 3 F := by
  by_contra denial
  have cap := nup_bound.mp lim
  have h : FirstFailure F := by
    refine ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr denial),?_⟩
    intro H s a
    exact through_twenty i.toInputs H (fun _ z => sz _ (s z)) (nup_bound.mpr (by omega))
  exact h.exclude21 i cap

end Sauer.Links
