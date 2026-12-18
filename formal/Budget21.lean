import Twenty

/- Sharper total cost for an arbitrary first failure. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem row_balance (none : ∀ U ∈ M, (alts F M U).card ≠ 1) :
    quietRows F M + books F M + others F M = M.card := by
  have one : ∀ U ∈ M, emptyRow F M U + book F M U + several F M U = 1 := by
    intro U u
    have := none U u
    by_cases zero : (alts F M U).card = 0
    · simp [emptyRow,several,book,zero]
    have two : 2 ≤ (alts F M U).card := by omega
    by_cases b : book F M U = 0
    · simp [emptyRow,zero,several,b,two]
    have c : book F M U = 1 := by unfold book at b ⊢; split_ifs at b ⊢ <;> omega
    simp [emptyRow,zero,several,c]
  have q := sum_congr (s₁:=M) rfl one
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at q
  exact q

/-- Keeping the cost of empty rows and the one-row bonus saves a full unit. -/
theorem FirstFailure.budget (h : FirstFailure F) (low : UpToNine α)
    (m : MaximalSize F M) :
    3*books F M + others F M < nup F ∧
    (∑ v ∈ pts F, tau 2 (Link v F)) + 2 ≤
      14*nup F + ((pts F).card-10)*books F M := by
  have n := h.order low
  have ub := total_bill m h.sz n
  have e := lemma_six F M h.sz m
  have f := h.fail
  rw [max_nup m] at f ⊢
  unfold Economy at e
  have eq : ((pts F).card-7)*books F M = ((pts F).card-10)*books F M + 3*books F M := by
    rw [←add_mul,show (pts F).card-10+3 = (pts F).card-7 by omega]
  rw [eq] at ub
  have a : (∑ v ∈ pts F, tau 2 (Link v F)) ≤ ∑ v ∈ pts F, bill v F M :=
    sum_le_sum fun v _ => (bills m h.sz v).1
  by_cases q : ∀ U ∈ M, (alts F M U).card ≠ 1
  · have := row_balance q
    omega
  push Not at q
  obtain ⟨U,u,p⟩ := q
  have := single_bonus m h.sz u p
  omega

theorem FirstFailure.cost_limit (h : FirstFailure F) (low : UpToNine α)
    (cap : nup F ≤ 21) :
    (∑ v ∈ pts F, tau 2 (Link v F)) + 2 ≤ 14*nup F + 6*((pts F).card-10) := by
  obtain ⟨M,m⟩ := pack_exists F
  obtain ⟨cost,s⟩ := h.budget low m
  have a := Nat.mul_le_mul_left ((pts F).card-10) (show books F M ≤ 6 by omega)
  rw [mul_comm _ 6] at a
  omega

end Sauer.Links
