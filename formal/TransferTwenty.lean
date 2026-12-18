import Twenty

/- Ordered-link transfer from the four-set theorem. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem four_twenty_bound (i : Inputs)
    (A : Family α) (sz : Uniform 4 A) (limit : Limited 20 A ∨ (pts A).card ≤ 11) :
    Paid 3 A := by
  rcases limit with m|n
  · exact through_twenty i A sz m
  exact on_points (nine_pays_ten (nine_transfer i.nine)) sz n

theorem twenty_local_cover (i : Inputs) (hr : 3 ≤ r)
    (sz : Uniform (r+1) F) (cap : Mixed r 20 11 F) :
    Paid r F :=
  mixed_transfer (four_twenty_bound i) hr sz cap

variable {n : ℕ} {G : Family (Fin n)}

/-- All four finite inputs are explicit hypotheses, not axioms. -/
theorem erdos_719_local_twenty (i : Inputs)
    (hr : 3 ≤ r) (h : G.IsUniform r) (cap : Mixed r 20 11 (simplices G r)) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  corollary (four_twenty_bound i) hr h cap

theorem erdos_719_twenty (i : Inputs)
    (hr : 3 ≤ r) (h : G.IsUniform r)
    (cap : ∀ M ⊆ simplices G r, Packed M → M.card ≤ 20) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  erdos_719_local_twenty i hr h (Mixed.by_packing cap)




end Sauer.Links
