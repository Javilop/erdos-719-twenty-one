import Costly

/- Fourteen vertices, the two aggregate inequalities for a failure. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem FirstFailure.order (h : FirstFailure F) (low : UpToNine α) : 12 ≤ (pts F).card := by
  have ne : F.Nonempty := by
    by_contra! a
    have z : tau 3 F ≤ 0 := by
      refine tau_le ⟨∅,?_,?_,le_rfl⟩
      · simp [Uniform]
      · simp [a,Covers]
    have := h.fail
    omega
  obtain ⟨U,u⟩ := ne
  obtain ⟨x,z⟩ := card_pos.mp (show 0 < U.card by rw [h.sz _ u];decide)
  have v := point_iff.mpr ⟨U,u,z⟩
  have := card_lt_card (link_strict v)
  have := (h.costly low v).order
  omega

theorem FirstFailure.total (h : FirstFailure F) (low : UpToNine α) (cap : nup F ≤ 21) :
    (∑ v ∈ pts F, tau 2 (Link v F)) + 1 ≤ 14*nup F + 6*((pts F).card-10) := by
  have n := h.order low
  obtain ⟨M,m⟩ := pack_exists F
  have ub := total_bill m h.sz n
  have e := lemma_six F M h.sz m
  have f := h.fail
  rw [max_nup m] at f cap ⊢
  unfold Economy at e
  have eq : ((pts F).card-7)*books F M = ((pts F).card-10)*books F M + 3*books F M := by
    rw [←add_mul,show (pts F).card-10+3 = (pts F).card-7 by omega]
  rw [eq] at ub
  have k := Nat.mul_le_mul_left ((pts F).card-10) (show books F M ≤ 6 by omega)
  have a : (∑ v ∈ pts F, tau 2 (Link v F)) ≤ ∑ v ∈ pts F, bill v F M :=
    sum_le_sum fun v _ => (bills m h.sz v).1
  omega

theorem FirstFailure.cap20 (h : FirstFailure F) (low : UpToNine α) (cap : nup F ≤ 20) :
    12 ≤ (pts F).card ∧ (pts F).card ≤ 14 := by
  have n := h.order low
  have ub := h.total low (by omega)
  have a : (∑ _v ∈ pts F, 21) ≤ ∑ v ∈ pts F, tau 2 (Link v F) :=
    sum_le_sum fun v p => (h.costly low p).price
  rw [sum_const,smul_eq_mul] at a
  omega


end Sauer.Links
