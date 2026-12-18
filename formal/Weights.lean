import Levels

/- The correction for quads containing two or more missing triples. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def wt (D : Family α) (T : Finset α) := (subrows D T).card - 1
def allWt (D : Family α) := ∑ T ∈ layer α 4, wt D T
def dark (D : Family α) := (layer α 4).filter fun T => (subrows D T).card = 4
def deg2 (D : Family α) (I : Finset α) := (supers D I).card
def power (d : ℕ) := d.choose 2 + 3 - 2*d
def loadPair (D : Family α) := ∑ I ∈ layer α 2, power (deg2 D I)
def darkEx (D : Family α) (I : Finset α) := deg2 D I - 3

theorem mem_dark (sz : Uniform 3 D) :
    T ∈ dark D ↔ T.card = 4 ∧ T.powersetCard 3 ⊆ D := by
  simp only [dark,mem_filter,on_layer,sub_count sz]
  refine and_congr_right ?_
  intro h
  have c : (T.powersetCard 3).card = 4 := by rw [card_powersetCard,h];decide
  constructor
  · intro p
    have := eq_of_subset_of_card_le inter_subset_right (p.symm ▸ c.le :
        (T.powersetCard 3).card ≤ (D ∩ T.powersetCard 3).card)
    exact inter_eq_right.mp this
  intro p
  rwa [inter_eq_right.mpr p]

theorem dark_uniform (D : Family α) : Uniform 4 (dark D) :=
  fun _ t => on_layer.mp (mem_filter.mp t).1

theorem zero_wt {n : ℕ} (H : Family (Fin n)) (T : Finset (Fin n)) (h : T.card = 4) :
    (if T ∈ simplices H 3 then 1 else 0) +
      (subrows (layer (Fin n) 3 \ H) T).card = 1 + wt (layer (Fin n) 3 \ H) T := by
  have t : T ∈ simplices H 3 ↔ subrows (layer (Fin n) 3 \ H) T = ∅ := by
    rw [simplex,and_iff_right h]
    constructor
    · intro s
      ext E
      simp only [subrows,mem_filter,mem_sdiff,on_layer,notMem_empty,iff_false]
      exact fun a => a.1.2 (s (mem_powersetCard.mpr ⟨a.2,a.1.1⟩))
    intro z E e
    by_contra v
    exact notMem_empty E (z ▸ (show E ∈ subrows (layer (Fin n) 3 \ H) T from
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨on_layer.mpr (mem_powersetCard.mp e).2,v⟩,
        (mem_powersetCard.mp e).1⟩))
  by_cases a : T ∈ simplices H 3
  · simp [wt,a,t.mp a]
  rw [if_neg a,wt]
  have v := Nat.pos_of_ne_zero (mt (card_eq_zero.mp) (mt t.mpr a))
  omega

variable {n : ℕ} {G : Family (Fin n)}

theorem comp_uniform (G : Family (Fin n)) : Uniform 3 (layer (Fin n) 3 \ G) :=
  fun _ e => on_layer.mp (mem_sdiff.mp e).1

theorem comp_size (u : G.IsUniform 3) :
    (layer (Fin n) 3 \ G).card + G.card = n.choose 3 := by
  have s : G ⊆ layer (Fin n) 3 := fun _ h => on_layer.mpr (u _ h)
  rw [card_sdiff_add_card_eq_card s,layer_size,Fintype.card_fin]

theorem four_eq (G : Family (Fin n)) :
    (simplices G 3).card + (layer (Fin n) 3 \ G).card * (n-3) =
      n.choose 4 + allWt (layer (Fin n) 3 \ G) := by
  have l := sum_congr (s₁:=layer (Fin n) 4) rfl
    (fun T t => zero_wt G T (on_layer.mp t))
  rw [sum_add_distrib,sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    inter_eq_right.mpr (show simplices G 3 ⊆ layer (Fin n) 4 from
      fun _ h => on_layer.mpr (simplex.mp h).1),down_sum (comp_uniform G)
      (by decide : 3 ≤ 4),sum_const,smul_eq_mul,mul_one,layer_size,Fintype.card_fin] at l
  simpa only [show 4-3=1 by decide,Nat.choose_one_right,allWt] using l

end Missing

end Sauer.Links
