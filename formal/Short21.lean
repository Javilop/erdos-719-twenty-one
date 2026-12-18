import TenRemoval
import MissingPairs

/- New graph inputs, and the two-missing-pair case on eleven vertices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- The extra two columns of the graph table, at deletion threshold two. -/
def GraphEightNine : Prop :=
  ∀ G : Family (Fin 12), Uniform 2 G → G.Nonempty → NoLinkReduction 1 G →
    StableAt 11 G → 8 ≤ (pts G).card → (pts G).card ≤ 9 →
    2*(pts G).card+1 ≤ G.card

/-- Only graphs with 13 or 11 absent pairs require a cut calculation.
    This formulation uses the graph of present pairs with a size upper bound. -/
def ShadowTwelve : Prop :=
  ∀ Q : Family (Fin 12), Uniform 2 Q → (pts Q).card = 12 →
    (∀ v ∈ pts Q, 5 ≤ (Link v Q).card) →
    ∀ p : ℕ, (p = 11 ∨ p = 12) →
    (∀ A : Finset (Fin 12), 2*p+1 ≤ (internalEdges Q A).card) →
    32+2*p ≤ Q.card

structure Inputs21 : Prop extends Inputs where
  tenRemoval : TenDeletionCheck
  extra : GraphEightNine
  shadow12 : ShadowTwelve

theorem point_deletion_11 (sz : Uniform 3 H) (p : v ∈ pts H) (w : (pts H).card ≤ 11) :
    (shadow H).card ≤ (pts (Link v H)).card + 45 := by
  let G := shadow H
  have ins : Inside ((pts H).erase v) (GreedyCut.removePoint v G) := by
    intro T t x z
    obtain ⟨u,n⟩ := mem_filter.mp t
    have q : x ∈ pts (shadow H) := inside_pts _ u z
    rw [shadow_order sz] at q
    exact mem_erase.mpr ⟨fun h => n (h ▸ z),q⟩
  have a := pairs_cap (fun _ z => uniform_shadow H _ (mem_filter.mp z).1) ins
  rw [card_erase_of_mem p] at a
  have b := a.trans (Nat.choose_le_choose 2 (show (pts H).card-1 ≤ 10 by omega))
  rw [show Nat.choose 10 2 = 45 by decide] at b
  have c := GreedyCut.removePoint_card (uniform_shadow H) v
  rw [GreedyCut.deg_link (uniform_shadow H),degree_eq] at c
  change (GreedyCut.removePoint v (shadow H)).card ≤ 45 at b
  omega

variable {A : Family (Fin 12)}

theorem Costly.shadow12 (x : Costly A) (d : Table A) (cut : ShadowTwelve)
    (n : (pts A).card = 12) (p : nup A = 11 ∨ nup A = 12) :
    32+2*nup A ≤ (shadow A).card := by
  apply cut _ (uniform_shadow A) (by rwa [shadow_order x.sz]) _ _ p
  · intro Y
    exact x.high.trans_le (shadow_cut x.sz Y)
  rw [shadow_order x.sz]
  intro v t
  rw [degree_eq]
  exact (d v t).five

/-- If only two pairs are absent, at least three points have degree eight or nine. -/
theorem Costly.just_two (x : Costly A) (d : Table A) (i : Inputs21)
    (n : (pts A).card = 11) (p : nup A = 11) (e : (shadow A).card = 53) :
    72 ≤ A.card := by
  let B := pts (missingPairs A)
  have miss := missing_size x.sz
  rw [n,show Nat.choose 11 2 = 55 by decide] at miss
  obtain ⟨u,s,_⟩ := missing_info (Subset.refl (missingPairs A))
  have b : 3 ≤ B.card := by
    have cap : (missingPairs A).card ≤ B.card.choose 2 := pairs_cap u inside_pts
    by_contra! h
    have k := cap.trans (Nat.choose_le_choose 2 (show B.card ≤ 2 by omega))
    rw [show Nat.choose 2 2 = 1 by decide] at k
    omega
  have line : ∀ v ∈ pts A, 2*(pts (Link v A)).card + (if v ∈ B then 1 else 0) ≤
      (Link v A).card := by
    intro v t
    split
    · rename_i h
      have lo := point_deletion_11 x.sz t n.le
      have st := x.stable (nine_transfer i.nine) v
      rw [p] at st
      exact i.extra _ (at_link_size x.sz) (point_link t) (x.irr.lower x.sz v) st (by omega)
        (missing_degree h n)
    have h := card_lt_card (link_strict t)
    simpa using (d v t).first p.le (by omega)
  have sum := sum_le_sum line
  have l : ∑ v ∈ pts A, (if v ∈ B then 1 else 0 : ℕ) = B.card := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,
      show (pts A).filter (· ∈ B) = B from
        Finset.ext fun _ => mem_filter.trans ⟨And.right,fun h => ⟨s h,h⟩⟩]
  rw [sum_add_distrib,←mul_sum,sum_degrees x.sz,l,link_card_sum x.sz] at sum
  omega

end Sauer.Links
