import Rings
import SQS

/- The three orbit sizes in the conditioned design are 20, 40 and 30. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def seed : Finset (Fin 14) := {0,1,2,6}

theorem seed_mem : seed ∈ blocksFourteen := by
  let x : Tile 14 := ⟨0,1,2,6⟩
  have t : x ∈ tilesFourteen := List.mem_cons.mpr (Or.inl rfl)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,t,rfl⟩)

def countIn (k : ℕ) (xs : List (Tile 14)) : ℕ :=
  (xs.filter fun x => decide ((seed ∩ x.row).card = k)).length

theorem count_exact (k : ℕ) (xs : List (Tile 14)) (v : Tile.valid xs) :
    (ringAt seed (Tile.family xs) k).card = countIn k xs := by
  induction xs with
  | nil => simp [countIn,ringAt,Tile.family]
  | cons x xs ih =>
    have u := v
    simp only [Tile.valid,Bool.and_eq_true] at u
    have a := (Tile.sound _ v).1
    have c := (Tile.sound _ u.2).1
    have eq : Tile.family (x::xs) = insert x.row (Tile.family xs) := by simp [Tile.family]
    have fresh : x.row ∉ Tile.family xs := by
      intro z
      rw [eq,insert_eq_of_mem z,c,List.length_cons] at a
      omega
    rw [eq]
    by_cases h : (seed ∩ x.row).card = k
    · have l : x.row ∉ ringAt seed (Tile.family xs) k := fun z => fresh (mem_filter.mp z).1
      rw [show ringAt seed (insert x.row (Tile.family xs)) k =
        insert x.row (ringAt seed (Tile.family xs) k) by simp [ringAt,filter_insert,h],
        card_insert_of_notMem l,ih u.2]
      simp [countIn,h]
    rw [show ringAt seed (insert x.row (Tile.family xs)) k =
        ringAt seed (Tile.family xs) k by simp [ringAt,filter_insert,h],ih u.2]
    simp [countIn,h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem seed_bound : FiberBound blocksFourteen seed := by
  have c : countIn 0 tilesFourteen = 20 ∧ countIn 1 tilesFourteen = 40 ∧
      countIn 2 tilesFourteen = 30 := by decide +kernel
  have v : Tile.valid tilesFourteen = true := by decide +kernel
  intro k a
  rw [blocksFourteen,count_exact k _ v]
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · rw [c.1];decide
  · rw [c.2.1];decide
  · rw [c.2.2];decide

end Missing

end Sauer.Links
