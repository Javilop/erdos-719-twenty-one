import Twin
import Weights

/- Two second moment consequences from the five possible multiplicities. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

theorem one_power {d : ℕ} (a : d ≤ 12) : power d + 2*d = d.choose 2 + 3 := by
  have t : ∀ i : Fin 13, power i.val + 2*i.val = i.val.choose 2 + 3 := by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le a⟩

theorem load_eq (sz : Uniform 3 D) (n : Fintype.card α = 14) :
    loadPair D + 6*D.card = (∑ T ∈ layer α 4, (subrows D T).card.choose 2) + 273 := by
  have e : ∀ I ∈ layer α 2, power (deg2 D I) + 2*(supers D I).card =
      (supers D I).card.choose 2 + 3 := by
    intro I i
    have l := up_bound sz (on_layer.mp i) (by decide : 2 ≤ 3)
    rw [n,show (14-2 : ℕ).choose (3-2) = 12 by decide] at l
    exact one_power l
  have b := sum_congr (s₁:=layer α 2) rfl e
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,up_sum sz,sum_const,smul_eq_mul,layer_size,
    n,show Nat.choose 14 2 = 91 by decide,show Nat.choose 3 2 = 3 by decide,
    ←second_moment sz] at b
  unfold loadPair
  omega

theorem moment_high (sz : Uniform 3 D) (n : Fintype.card α = 14) :
    loadPair D + 6*D.card ≤ 2*allWt D + 273 := by
  have l : (∑ T ∈ layer α 4, (subrows D T).card.choose 2) ≤ ∑ T ∈ layer α 4, 2 * wt D T := by
    refine sum_le_sum ?_
    intro T t
    have b := down_bound sz (on_layer.mp t)
    rw [show Nat.choose 4 3 = 4 by decide] at b
    have m : ∀ i : Fin 5, i.val.choose 2 ≤ 2 * (i.val-1) := by decide +kernel
    exact m ⟨_,Nat.lt_succ_of_le b⟩
  rw [←mul_sum] at l
  exact (load_eq sz n).trans_le (Nat.add_le_add_right l _)

theorem moment_dark (sz : Uniform 3 D) (n : Fintype.card α = 14) :
    2*(loadPair D + 6*D.card) ≤ 3*allWt D + 3*(dark D).card + 546 := by
  have l : (∑ T ∈ layer α 4, 2*(subrows D T).card.choose 2) ≤ ∑ T ∈ layer α 4,
      (3 * wt D T + 3 * (if (subrows D T).card = 4 then 1 else 0)) := by
    refine sum_le_sum ?_
    intro T t
    have b := down_bound sz (on_layer.mp t)
    rw [show Nat.choose 4 3 = 4 by decide] at b
    have m : ∀ i : Fin 5, 2*i.val.choose 2 ≤ 3 * (i.val-1) + 3 * (if i.val = 4 then 1 else 0) :=
      by decide +kernel
    exact m ⟨_,Nat.lt_succ_of_le b⟩
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_boole,Nat.cast_id] at l
  rw [load_eq sz n]
  unfold allWt dark
  omega

end Missing

end Sauer.Links
