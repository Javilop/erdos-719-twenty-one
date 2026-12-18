import Eighty
import TransferTwenty
import TuranData

/- Rank three through fourteen vertices. Above twenty the proof has no external premises. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing

theorem block_inequality {n c : ℕ} (H : Family (Fin n)) (pos : 0 < n)
    {A : Family (Fin n)} (cp : 0 < c)
    (bl : A.card = c ∧ Uniform 4 A ∧ Packed A) :
    (simplices H 3).card * c ≤ n.choose 4 * nup (simplices H 3) := by
  have sz : Uniform 4 (simplices H 3) := fun _ h => (simplex.mp h).1
  have s : (pts (simplices H 3)).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (pts (simplices H 3))
  exact cap_by_blocks pos sz s (nup_bound.mpr le_rfl) bl.1 cp bl.2.1 bl.2.2

/-- Standalone. No graph tables or assumptions on smaller packings. -/
theorem twenty_two {H : Family (Fin 14)} (h : H.IsUniform 3) (big : 284 ≤ H.card) :
    22 ≤ nup (simplices H 3) := by
  have z := block_inequality H (by decide) (by decide : 0 < 91) blocksFourteen_spec
  have a := four_eq H
  have d := comp_size h
  have m := moment_high (comp_uniform H) (Fintype.card_fin 14)
  rw [show Nat.choose 14 4 = 1001 by decide] at z a
  rw [show Nat.choose 14 3 = 364 by decide] at d
  by_cases e : (layer (Fin 14) 3 \ H).card = 80
  · exact packing_when_eighty e
  omega

theorem dense12 {H : Family (Fin 12)} (h : H.IsUniform 3)
    (large : 21 ≤ nup (simplices H 3)) :
    H.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 + 3*nup (simplices H 3) := by
  have z := block_inequality H (by decide) (by decide : 0 < 51) blocksTwelve_spec
  have a := four_eq H
  have d := comp_size h
  have u := Turan.lower12
  rw [show Nat.choose 12 4 = 495 by decide] at z a
  rw [show Nat.choose 12 3 = 220 by decide] at d
  omega

theorem dense13 {H : Family (Fin 13)} (h : H.IsUniform 3)
    (large : 21 ≤ nup (simplices H 3)) :
    H.card ≤ Hypergraph.cliqueExtremalNumber 13 3 4 + 3*nup (simplices H 3) := by
  have z := block_inequality H (by decide) (by decide : 0 < 65) blocksThirteen_spec
  have a := four_eq H
  have d := comp_size h
  have u := Turan.lower13
  rw [show Nat.choose 13 4 = 715 by decide] at z a
  rw [show Nat.choose 13 3 = 286 by decide] at d
  omega

theorem dense14 {H : Family (Fin 14)} (h : H.IsUniform 3)
    (large : 21 ≤ nup (simplices H 3)) :
    H.card ≤ Hypergraph.cliqueExtremalNumber 14 3 4 + 3*nup (simplices H 3) := by
  have z := block_inequality H (by decide) (by decide : 0 < 91) blocksFourteen_spec
  have a := four_eq H
  have d := comp_size h
  have u := Turan.lower14
  rw [show Nat.choose 14 4 = 1001 by decide] at z a
  rw [show Nat.choose 14 3 = 364 by decide] at d
  have m := moment_high (comp_uniform H) (Fintype.card_fin 14)
  have p := twenty_two h
  omega

end Missing

variable {n : ℕ} {G : Family (Fin n)}

theorem above_twenty (h : G.IsUniform 3) (lo : 12 ≤ n) (hi : n ≤ 14)
    (large : 21 ≤ nup (simplices G 3)) : Conclusion G 3 := by
  have bound : G.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 + 3*nup (simplices G 3) := by
    rcases (show n = 12 ∨ n = 13 ∨ n = 14 by omega) with rfl|rfl|rfl
    · exact Missing.dense12 h large
    · exact Missing.dense13 h large
    · exact Missing.dense14 h large
  obtain ⟨M,q⟩ := pack_exists (simplices G 3)
  obtain ⟨D,s,b⟩ := partition_of_packing h q.1 q.2.1
  rw [← max_nup q] at b
  refine ⟨D,s,?_⟩
  change D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4
  omega

/-- Rank three on at most fourteen vertices, with the four explicit finite inputs. -/
theorem erdos_719_rank_three_fourteen (i : Inputs) (h : G.IsUniform 3) (hi : n ≤ 14) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3+1) := by
  by_cases low : n ≤ 11
  · exact of_order (nine_pays_ten (nine_transfer i.nine)) (by decide : 3 ≤ 3) low h
  by_cases small : nup (simplices G 3) ≤ 20
  · exact erdos_719_twenty i (by decide) h (nup_bound.mpr small)
  exact above_twenty h (by omega) hi (by omega)

end Sauer.Links
