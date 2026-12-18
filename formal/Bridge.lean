import Nineteen
import ThroughFourteen
import TransferTwentyOne

/- Match the telescope of Erdős 719 outside our additional hypotheses.
   Lean checks each application without importing a conjecture as a proof. -/
set_option autoImplicit false
open Finset Sauer.Small
namespace Sauer.Links

theorem on_eight_extra (ten : TenCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), n ≤ r+8 →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H hn h
  exact erdos_719_at_most_eight_extra ten hr hn h

theorem with_local_condition (ten : TenCheck) (seven : SevenCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 14 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_local ten seven hr h cap

theorem with_fourteen (ten : TenCheck) (seven : SevenCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 14) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_fourteen ten seven hr h cap

theorem with_local_sixteen (ten : TenCheck) (eight : EightCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 16 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_local_sixteen ten eight hr h cap

theorem with_sixteen (ten : TenCheck) (eight : EightCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 16) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_sixteen ten eight hr h cap

theorem with_local_nineteen (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 19 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_local_nineteen nine graph cut hr h cap

theorem with_nineteen (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 19) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_nineteen nine graph cut hr h cap

theorem with_local_twenty (i : Inputs) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 20 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_local_twenty i hr h cap

theorem with_twenty (i : Inputs) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 20) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_twenty i hr h cap

theorem through_fourteen_points (i : Inputs) :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))), n ≤ 14 →
    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  intro n H hn h
  exact erdos_719_rank_three_fourteen i h hn

theorem through_fourteen_dense :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))), 12 ≤ n → n ≤ 14 →
    21 ≤ nup (simplices H 3) →
    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  intro n H lo hi p h
  exact above_twenty h lo hi p

theorem twenty_two_packed :
    ∀ H : Finset (Finset (Fin 14)), H.IsUniform 3 → 284 ≤ H.card →
      ∃ M ⊆ simplices H 3, Packed M ∧ 22 ≤ M.card := by
  intro H h e
  obtain ⟨M,q⟩ := pack_exists (simplices H 3)
  exact ⟨M,q.1,q.2.1,(max_nup q) ▸ Missing.twenty_two h e⟩

theorem ten_removed (nine : NineCheck) (ten : TenDeletionCheck) :
    ∀ {α : Type*} [LinearOrder α] (A : Family α), Uniform 3 A → Limited 10 A →
    ∃ P, MaximalSize A P ∧ tau 2 (A \ P) ≤ 2*nup A := by
  intro α inst A u h
  exact remove_ten nine ten A u h

theorem cover_twenty_one (i : Inputs21) :
    ∀ {α : Type*} [LinearOrder α] {r : ℕ}, 3 ≤ r → ∀ A : Family α,
    Uniform (r+1) A → Limited 21 A → Paid r A := by
  intro α inst r hr A u h
  exact twenty_one_local_cover i hr u (Mixed.by_packing h)

theorem with_local_twenty_one (i : Inputs21) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 21 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_local_twenty_one i hr h cap

theorem with_twenty_one (i : Inputs21) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 21) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact erdos_719_twenty_one i hr h cap

end Sauer.Links
