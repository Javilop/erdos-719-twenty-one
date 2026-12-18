import CheapCut
import Costly
import Stable

/- Fourteen vertices, Lemmas 3 to 5. The graph table and its consequences. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- The order-independent lines and each line depending on the deletion threshold. -/
structure Floors (p q g : ℕ) : Prop where
  five : 5 ≤ q
  upper : q ≤ 12
  base : q + 3 ≤ g
  middle : 6 ≤ q → q ≤ 11 → q + 5 ≤ g
  first : p ≤ 11 → q ≤ 11 → 2*q ≤ g
  second : p ≤ 12 → 6 ≤ q → q ≤ 11 → 2*q ≤ g+1
  third : p ≤ 13 → q ≤ 11 → 2*q ≤ g+2
  fourth : p ≤ 14 → 9 ≤ q → q ≤ 11 → 2*q ≤ g+4
  full_a : p ≤ 10 → q = 12 → 24 ≤ g
  full_b : p ≤ 12 → q = 12 → 21 ≤ g

/-- Lemma 4 of the paper. Taking p = 15 retains just the unconditional rows.
    The two point types can host isolated vertices. The graph is counted on its support. -/
def DeletionCheck : Prop :=
  ∀ n : ℕ, (n = 12 ∨ n = 13) → ∀ G : Family (Fin n),
    Uniform 2 G → G.Nonempty → NoLinkReduction 1 G → (pts G).card ≤ 12 →
    ∀ p : ℕ, 10 ≤ p → p ≤ 15 → (p < 15 → StableAt p G) →
    Floors p (pts G).card G.card

def Table (H : Family α) :=
  ∀ v ∈ pts H, Floors (nup H) (pts (Link v H)).card (Link v H).card

theorem Costly.table {n : ℕ} {A : Family (Fin n)} (x : Costly A)
    (ord : n = 12 ∨ n = 13) (low : UpToNine (Fin n)) (check : DeletionCheck) :
    Table A := by
  intro v t
  have b := card_lt_card (link_strict t)
  have z := card_le_univ (pts A)
  rw [Fintype.card_fin] at z
  have ten := x.ten
  have a := check n ord _ (at_link_size x.sz) (point_link t)
    (x.irr.lower x.sz v) (by omega) (min (nup A) 15) (by omega) (by omega)
    (fun p => by rw [min_eq_left (show nup A ≤ 15 by omega)]; exact x.stable low v)
  obtain ⟨u,i,o,m,f,g,h,j,k,l⟩ := a
  exact ⟨u,i,o,m,fun c => f (by omega),fun c => g (by omega),fun c => h (by omega),
    fun c => j (by omega),fun c => k (by omega),fun c => l (by omega)⟩

theorem Table.density (d : Table H) (sz : Uniform 3 H) (cap : (pts H).card ≤ 13) :
    60 * (2*tau 2 H) + (pts H).card * 24 ≤ 60 * (shadow H).card :=
  GreedyCut.save (uniform_shadow H) (by rwa [shadow_order sz])
    (by rw [shadow_order sz];intro v p;rw [degree_eq];exact (d v p).five) (shadow_cut sz) |>
    fun z => by rwa [shadow_order sz] at z


end Sauer.Links
