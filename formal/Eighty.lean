import PinnedWeight

/- The exceptional case by averaging a packing with one prescribed block. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

variable {G : Family (Fin 14)} {B : Finset (Fin 14)}

theorem pin_average (d : (layer (Fin 14) 3 \ G).card = 80)
    (lim : Limited 21 (simplices G 3)) (b : B ∈ dark (layer (Fin 14) 3 \ G)) :
    offWt (layer (Fin 14) 3 \ G) B ≤ 84 := by
  let R := pinned seed B
  let A := distant B (layer (Fin 14) 4)
  let D := layer (Fin 14) 3 \ G
  let W (e : Equiv.Perm (Fin 14)) (X : Finset (Fin 14)) :=
    if X ∈ ren e blocksFourteen then wt D X else 0
  have t := dark_uniform _ _ b
  have s := blocksFourteen_spec.2.1
  have non : R.Nonempty := pinned_ne ((s _ seed_mem).trans t.symm)
  have col : ∀ X ∈ A, R.card * wt D X ≤ 12 * ∑ e ∈ R, W e X := by
    intro X x
    obtain ⟨v,u⟩ := mem_filter.mp x
    have q := min_hits s (on_layer.mp v) t (Fintype.card_fin 14) u seed_bound
    have y := Nat.mul_le_mul_right (wt D X) q
    rw [mul_assoc,phits,sum_mul] at y
    simpa only [ite_mul,one_mul,zero_mul,R,W,D] using y
  have high : (∑ e ∈ R, ∑ X ∈ A, W e X) ≤ R.card * 7 := by
    have c := sum_le_sum (s:=R) (fun e p => pinned_wt d lim b e p)
    rw [sum_const,smul_eq_mul] at c
    exact c
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr non)
  have y := sum_le_sum col
  rw [←mul_sum,←mul_sum,sum_comm (s:=A)] at y
  calc
    _ ≤ _ := y
    _ ≤ 12 * (R.card * 7) := Nat.mul_le_mul_left _ high
    _ = _ := by ring

/-- An alternative proof of the exceptional case. Only the block design is needed.
    It avoids a graph enumeration and has no finite external premises. -/
theorem packing_when_eighty (d : (layer (Fin 14) 3 \ G).card = 80) :
    22 ≤ nup (simplices G 3) := by
  by_contra! less
  have lim : Limited 21 (simplices G 3) := nup_bound.mpr (by omega)
  have sz : Uniform 4 (simplices G 3) := fun _ h => (simplex.mp h).1
  obtain ⟨c,u,p⟩ := blocksFourteen_spec
  have s : (pts (simplices G 3)).card ≤ 14 := by
    simpa only [Fintype.card_fin] using card_le_univ (pts (simplices G 3))
  have z := cap_by_blocks (by decide) sz s lim c (by decide) u p
  have a := four_eq G
  rw [show Nat.choose 14 4 = 1001 by decide] at z a
  exact exceptional_impossible (comp_uniform G) (Fintype.card_fin 14) d (by omega)
    (fun _ b => pin_average d lim b)

end Missing

end Sauer.Links
