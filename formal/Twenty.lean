import Limits
import LinkFloors
import SQS

/- Theorem 2. First packing number, point costs and design upper bounds. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- Exactly the three inputs from the preceding paper and the deletion table. -/
structure Inputs : Prop where
  nine : NineCheck
  graph : LinkGraphCheck
  cut : CutGraphCheck
  del : DeletionCheck

theorem Costly.bound12 (x : Costly H) (i : Inputs) (s : (pts H).card ≤ 12) :
    68 ≤ H.card := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) s
  have y := x.move g
  have d : Dense (ren f H) := ⟨y.sz,y.price,y.irr⟩
  have t := y.table (Or.inl rfl) (nine_transfer i.nine) i.del
  have e := y.short t d.order.2 (d.cuts i.graph i.cut).1
  rwa [g.row_count inside_pts] at e

theorem Costly.bound13 (x : Costly H) (i : Inputs) (s : (pts H).card ≤ 13) :
    53 ≤ H.card ∧ (nup H ≤ 12 → 64 ≤ H.card) := by
  by_cases a : (pts H).card ≤ 12
  · have := x.bound12 i a
    omega
  obtain ⟨f,g⟩ := assign (by decide : 0 < 13) s
  have y := x.move g
  have t := y.table (Or.inr rfl) (nine_transfer i.nine) i.del
  have e := y.thirteen t (by rw [g.support];omega)
  rwa [g.row_count inside_pts,g.nup_eq] at e

def heavy (F : Family α) (v : α) : ℕ := if 13 ≤ nup (Link v F) then 1 else 0

theorem FirstFailure.n14 (h : FirstFailure F) (i : Inputs) (cap : nup F ≤ 20)
    (ord : (pts F).card = 14) : False := by
  have low : UpToNine α := nine_transfer i.nine
  have ub := h.total low (by omega)
  rw [ord] at ub
  have b : (∑ v ∈ pts F, (21+6*heavy F v)) ≤ ∑ v ∈ pts F, tau 2 (Link v F) := by
    refine sum_le_sum ?_
    intro v p
    have d := h.costly low p
    have := d.ten
    have := d.high
    unfold heavy
    split <;> omega
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,ord] at b
  have dense : (∑ _v ∈ pts F, 64) ≤
      ∑ v ∈ pts F, ((Link v F).card + 11*heavy F v) := by
    refine sum_le_sum ?_
    intro v p
    have q := card_lt_card (link_strict p)
    have := (h.costly low p).bound13 i (by omega)
    unfold heavy
    split <;> omega
  rw [sum_const,smul_eq_mul,ord,sum_add_distrib,←mul_sum,link_card_sum h.sz] at dense
  obtain ⟨c,u,p⟩ := blocksFourteen_spec
  have z := cap_by_blocks (by decide) h.sz ord.le (nup_bound.mpr cap) c (by decide) u p
  rw [show Nat.choose 14 4 = 1001 by decide] at z
  omega

theorem FirstFailure.n12_13 (h : FirstFailure F) (i : Inputs) (cap : nup F ≤ 20)
    (lo : 12 ≤ (pts F).card) (ord : (pts F).card ≤ 13) : False := by
  have low : UpToNine α := nine_transfer i.nine
  have dense : (∑ _v ∈ pts F, 68) ≤ ∑ v ∈ pts F, (Link v F).card := by
    refine sum_le_sum ?_
    intro v p
    have q := card_lt_card (link_strict p)
    exact (h.costly low p).bound12 i (by omega)
  rw [sum_const,smul_eq_mul,link_card_sum h.sz] at dense
  by_cases a : (pts F).card ≤ 12
  · obtain ⟨c,u,p⟩ := blocksTwelve_spec
    have z := cap_by_blocks (by decide) h.sz a (nup_bound.mpr cap) c (by decide) u p
    rw [show Nat.choose 12 4 = 495 by decide] at z
    omega
  obtain ⟨c,u,p⟩ := blocksThirteen_spec
  have z := cap_by_blocks (by decide) h.sz ord (nup_bound.mpr cap) c (by decide) u p
  rw [show Nat.choose 13 4 = 715 by decide] at z
  omega

theorem through_twenty (i : Inputs) (F : Family α) (sz : Uniform 4 F) (lim : Limited 20 F) :
    Paid 3 F := by
  by_contra denial
  have cap := nup_bound.mp lim
  have h : FirstFailure F := by
    refine ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr denial),?_⟩
    intro H s a
    exact through_nineteen i.nine i.graph i.cut H (fun _ z => sz _ (s z))
      (nup_bound.mpr (by omega))
  obtain ⟨lo,hi⟩ := h.cap20 (nine_transfer i.nine) cap
  by_cases a : (pts F).card ≤ 13
  · exact h.n12_13 i cap lo a
  exact h.n14 i cap (by omega)


end Sauer.Links
