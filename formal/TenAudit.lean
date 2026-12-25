import TenDependencies

/-!
Updated conditional statements. Theorem 1 displays its five inputs separately.
The full bridge bundles the additional three inputs with them in Exhibited.
-/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.Ten

theorem deletion_check (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) (search : FinalSearch) : TenDeletionCheck := by
  exact ten_from_search nine del cut k1 search

theorem deletion_through_ten (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) (search : FinalSearch) :
    ∀ {α : Type*} [LinearOrder α] (A : Family α), Uniform 3 A → Limited 10 A →
    ∃ P, MaximalSize A P ∧ tau 2 (A \ P) ≤ 2*nup A := by
  intro α inst A u h
  exact ten_removed nine (ten_from_search nine del cut k1 search) A u h

theorem explicit_inputs (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) (search : FinalSearch) (graph : LinkGraphCheck)
    (extra : GraphEightNine) (shadow12 : ShadowTwelve) : Inputs21 := by
  exact Exhibited.legacy ⟨⟨nine,del,cut,k1,search⟩,graph,extra,shadow12⟩

theorem witness_inputs (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Witnesses) (search : FinalSearch) (graph : LinkGraphCheck)
    (k2 : K2Witnesses) (cuts : CutWitnesses) : Exhibited := by
  exact ⟨⟨nine,del,cut,k1_from_witnesses k1,search⟩,graph,k2_from_witnesses k2,
    cuts_from_witnesses cuts⟩

theorem covering (i : Exhibited) :
    ∀ {α : Type*} [LinearOrder α] {r : ℕ}, 3 ≤ r → ∀ A : Family α,
    Uniform (r+1) A → Limited 21 A → Paid r A := by
  intro α inst r hr A u h
  exact cover_twenty_one i.legacy hr A u h

theorem local_decomposition (i : Exhibited) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 21 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact with_local_twenty_one i.legacy r hr n H cap h

theorem decomposition (i : Exhibited) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 21) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact with_twenty_one i.legacy r hr n H cap h

theorem link_k1 (G : Family (Fin 21)) (k1 : K1Table) (u : Uniform 2 G)
    (ne : G.Nonempty) (no : NoLinkReduction 1 G) (st : StableAt 10 G)
    (q : (pts G).card = 9) (d : Minimum G 3)
    (e : ∃ v ∈ pts G, (Link v G).card = 3) : 21 ≤ G.card := by
  exact (k1_move k1 u ne no st d).nineThree q e

theorem degree_k1 (G : Family (Fin 21)) (k1 : K1Table) (u : Uniform 2 G)
    (ne : G.Nonempty) (no : NoLinkReduction 1 G) (st : StableAt 10 G)
    (q : (pts G).card = 10) (d : Minimum G 3) (e : G.card ≤ 22) : Minimum G 4 := by
  exact degree_floor d (by omega) q.le (k1_move k1 u ne no st d) (by omega)

theorem exchange_limit {α : Type*} [LinearOrder α] {F : Family α} (a : Costly F)
    (p : nup F = 10) (low : UpToNine α) (rank : Code α) :
    ∃ M, MaximalSize F M ∧ pts F = pts M ∧
      ∀ L, MaximalSize F L → energy F M + ((pts F).card - (pts L).card) ≤ energy F L := by
  obtain ⟨M,h⟩ := choose_packing a low p rank
  exact ⟨M,h.maximum,h.spans,h.loss⟩

theorem shadow_limit (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    {α : Type*} [LinearOrder α] {F : Family α} (a : Costly F) (p : nup F = 10) :
    ((pts F).card ≤ 12 → 51 ≤ (shadow F).card) ∧ 48 ≤ (shadow F).card := by
  have v := screen_shadow a nine p del cut
  exact ⟨v.small,v.large⟩

theorem checked_instance (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) {B : Family (Fin 21)} (a : Costly B) (p : nup B = 10)
    (rank : Code (Fin 21)) : ∃ J, Screened B J rank := by
  exact survived nine del cut k1 a p rank

end Sauer.Links.Ten

#print axioms Sauer.Links.Ten.irreducible_move
#print axioms Sauer.Links.Ten.stable_move
#print axioms Sauer.Links.Ten.deletion_at_ten
#print axioms Sauer.Links.Ten.twice_order
#print axioms Sauer.Links.Ten.residual_descent
#print axioms Sauer.Links.Ten.extend_one
#print axioms Sauer.Links.Ten.pair_touch
#print axioms Sauer.Links.Ten.residual_support
#print axioms Sauer.Links.Ten.survives_twice
#print axioms Sauer.Links.Ten.completions
#print axioms Sauer.Links.Ten.triple_shadow_move
#print axioms Sauer.Links.Ten.order_and_count
#print axioms Sauer.Links.Ten.short_shadow
#print axioms Sauer.Links.Ten.parity_allowed
#print axioms Sauer.Links.Ten.long_shadow
#print axioms Sauer.Links.Ten.three_test
#print axioms Sauer.Links.Ten.pair_formula
#print axioms Sauer.Links.Ten.five_holes
#print axioms Sauer.Links.Ten.one_miss
#print axioms Sauer.Links.Ten.dense_six
#print axioms Sauer.Links.Ten.complete_small
#print axioms Sauer.Links.Ten.degree_small
#print axioms Sauer.Links.Ten.residual_small
#print axioms Sauer.Links.Ten.k1_move
#print axioms Sauer.Links.Ten.degree_floor
#print axioms Sauer.Links.Ten.screen_link
#print axioms Sauer.Links.Ten.screen_shadow
#print axioms Sauer.Links.Ten.optimal_exists
#print axioms Sauer.Links.Ten.begin_exchange
#print axioms Sauer.Links.Ten.exchange
#print axioms Sauer.Links.Ten.use_insert
#print axioms Sauer.Links.Ten.unused
#print axioms Sauer.Links.Ten.exchange_cost
#print axioms Sauer.Links.Ten.exchange_step
#print axioms Sauer.Links.Ten.reachable_optimal
#print axioms Sauer.Links.Ten.stays_simple
#print axioms Sauer.Links.Ten.reachable_multiple
#print axioms Sauer.Links.Ten.outside_repeated
#print axioms Sauer.Links.Ten.kept_pair
#print axioms Sauer.Links.Ten.reachable_image
#print axioms Sauer.Links.Ten.original_pair
#print axioms Sauer.Links.Ten.optimal_spans
#print axioms Sauer.Links.Ten.choose_packing
#print axioms Sauer.Links.Ten.exchange_test
#print axioms Sauer.Links.Ten.survived
#print axioms Sauer.Links.Ten.ten_from_search
#print axioms Sauer.Links.Ten.DeletionInputs.ten
#print axioms Sauer.Links.Ten.Exhibited.legacy
#print axioms Sauer.Links.Ten.vertex_price
#print axioms Sauer.Links.Ten.witness_reduction
#print axioms Sauer.Links.Ten.witness_forbidden
#print axioms Sauer.Links.Ten.k1_from_witnesses
#print axioms Sauer.Links.Ten.no_leaf
#print axioms Sauer.Links.Ten.k2_from_witnesses
#print axioms Sauer.Links.Ten.cuts_from_witnesses
#print axioms Sauer.Links.Ten.deletion_check
#print axioms Sauer.Links.Ten.deletion_through_ten
#print axioms Sauer.Links.Ten.explicit_inputs
#print axioms Sauer.Links.Ten.witness_inputs
#print axioms Sauer.Links.Ten.covering
#print axioms Sauer.Links.Ten.local_decomposition
#print axioms Sauer.Links.Ten.decomposition
#print axioms Sauer.Links.Ten.link_k1
#print axioms Sauer.Links.Ten.degree_k1
#print axioms Sauer.Links.Ten.exchange_limit
#print axioms Sauer.Links.Ten.shadow_limit
#print axioms Sauer.Links.Ten.checked_instance
