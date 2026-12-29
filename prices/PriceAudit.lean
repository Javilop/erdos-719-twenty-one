import SharedPrices

set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.Price

theorem covering (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : Ten.K1Table) (search : Ten.FinalSearch) (sh : ShadowTwelve) :
    ∀ {α : Type*} [LinearOrder α] {r : ℕ}, 3 ≤ r → ∀ A : Family α,
    Uniform (r+1) A → Limited 21 A → Paid r A := by
  intro α inst r hr A u h
  exact cover_twenty_one ⟨nine,del,cut,k1,search⟩ sh hr A u h

theorem local_decomposition (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : Ten.K1Table) (search : Ten.FinalSearch) (sh : ShadowTwelve) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 21 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact local_twenty_one ⟨nine,del,cut,k1,search⟩ sh r hr n H cap h

theorem decomposition (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : Ten.K1Table) (search : Ten.FinalSearch) (sh : ShadowTwelve) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 21) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact global_twenty_one ⟨nine,del,cut,k1,search⟩ sh r hr n H cap h

theorem score_test {α : Type*} [LinearOrder α] {F : Family α}
    (nine : NineCheck) (ten : TenDeletionCheck) (del : DeletionCheck)
    (sh : ShadowTwelve) (d : Costly F) (c : (pts F).card ≤ 12) :
    70 ≤ F.card ∧ 167 ≤ 2*F.card + tau 2 F + (if (pts F).card = 11 then 2 else 0) := by
  exact local_score nine ten del sh d c

theorem six_test {α : Type*} [LinearOrder α] {F : Family α}
    (n : (pts F).card = 13) (allv : ∀ u ∈ pts F, Costly (Link u F))
    (l : ∀ u ∈ pts F, 11 ≤ nup (Link u F)) : (shortLinks F).card ≤ 6 := by
  exact short_count n allv l

end Sauer.Links.Price

#print axioms Sauer.Links.Price.remove_two
#print axioms Sauer.Links.Price.full_twelve
#print axioms Sauer.Links.Price.local_score
#print axioms Sauer.Links.Price.adjacent_symm
#print axioms Sauer.Links.Price.self_out
#print axioms Sauer.Links.Price.unique_absence
#print axioms Sauer.Links.Price.short_count
#print axioms Sauer.Links.Price.exclude
#print axioms Sauer.Links.Price.four
#print axioms Sauer.Links.Price.either_bound
#print axioms Sauer.Links.Price.cover_twenty_one
#print axioms Sauer.Links.Price.local_twenty_one
#print axioms Sauer.Links.Price.global_twenty_one
#print axioms Sauer.Links.Price.covering
#print axioms Sauer.Links.Price.local_decomposition
#print axioms Sauer.Links.Price.decomposition
#print axioms Sauer.Links.Price.score_test
#print axioms Sauer.Links.Price.six_test
