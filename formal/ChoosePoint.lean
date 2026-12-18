import Neighbors

/- Averaging the vertex to remove, with isolated points left in the ground set. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace GreedyCut
variable {x y : α} {S : Finset α} {w : ℕ → ℕ} {a : ℕ}

/-- A scaled lower bound on twice the cut size minus the edge count.
    The local recurrence comes from averaging the choice of the last point. -/
def Allowed (w : ℕ → ℕ) (a : ℕ) :=
  ∀ d : ℕ, (d+1)*w d ≤ a*(d%2) + d*w (d-1)

def potential (w : ℕ → ℕ) (F : Family α) (S : Finset α) :=
  ∑ y ∈ S, w (deg F y)

theorem one_column (sz : Uniform 2 F) (ins : Inside S F) (ok : Allowed w a) (ys : y ∈ S) :
    S.card * w (deg F y) ≤ a * (deg F y % 2) +
      ∑ x ∈ S.erase y, w (deg (removePoint x F) y) := by
  let D := adj F y
  let R := S.erase y \ D
  have b : D ⊆ S.erase y := adj_sub ins y
  have count : S.card = deg F y + 1 + R.card := by
    have le := card_le_card b
    have := card_sdiff_of_subset b
    rw [card_erase_of_mem ys] at this le
    have p := card_pos.mpr (show S.Nonempty from ⟨_,ys⟩)
    change S.card = D.card + 1 + (S.erase y \ D).card
    omega
  have ci : ∀ x ∈ D, deg (removePoint x F) y = deg F y - 1 := by
    intro x h
    exact (congrArg card (lost sz (mem_erase.mp (b h)).1)).trans (card_erase_of_mem h)
  have co : ∀ x ∈ R, deg (removePoint x F) y = deg F y := by
    intro x h
    obtain ⟨s,e⟩ := mem_sdiff.mp h
    exact congrArg card ((lost sz (mem_erase.mp s).1).trans (erase_eq_of_notMem e))
  have eq : (∑ x ∈ S.erase y, w (deg (removePoint x F) y)) =
      D.card * w (deg F y - 1) + R.card * w (deg F y) := by
    rw [←sum_sdiff b,add_comm]
    have a1 := sum_congr (s₁:=D) rfl (fun x z => congrArg w (ci x z))
    have a2 := sum_congr (s₁:=R) rfl (fun x z => congrArg w (co x z))
    rw [a1,a2,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  rw [count,eq,add_mul]
  have z := ok (deg F y)
  change _ ≤ _ + (deg F y * _ + _)
  omega

theorem swap_erase (f : α → α → ℕ) (S : Finset α) :
    (∑ y ∈ S, ∑ x ∈ S.erase y, f x y) = ∑ x ∈ S, ∑ y ∈ S.erase x, f x y := by
  have move (v : α) : S.erase v = S.filter fun x => x ≠ v := by
    ext x; simp [and_comm]
  simp only [move,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    by_cases h : x = y
    · subst x; rfl
    · simp [h, Ne.symm h]

theorem pick (sz : Uniform 2 F) (ins : Inside S F) (ok : Allowed w a) (ne : S.Nonempty) :
    ∃ x ∈ S, potential w F S ≤ a * (deg F x % 2) +
      potential w (removePoint x F) (S.erase x) := by
  have l := sum_le_sum (s:=S) (fun y z => one_column sz ins ok z)
  rw [←mul_sum,sum_add_distrib,swap_erase] at l
  by_contra! h
  have t := sum_lt_sum_of_nonempty ne h
  rw [sum_const,smul_eq_mul,sum_add_distrib] at t
  exact t.not_ge l

end GreedyCut

end Sauer.Links
