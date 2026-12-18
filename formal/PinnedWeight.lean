import Seed

/- A packing meeting the distinguished dark block has at most seven other weight units. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

omit [Fintype α] in
theorem pack_charge (sz : Uniform 4 F) (pk : Packed F) (u : Uniform 3 D) :
    (∑ T ∈ F, (subrows D T).card) ≤ D.card := by
  rw [←incidence]
  calc
    _ ≤ ∑ _A ∈ D, 1 := by
      refine sum_le_sum ?_
      intro A a
      apply card_le_one.mpr
      intro X x Y y
      obtain ⟨p,q⟩ := mem_filter.mp x
      obtain ⟨r,s⟩ := mem_filter.mp y
      exact pk _ p _ r (touching_face ((sz X p).trans (sz Y r).symm)
        (by rw [u _ a,sz X p]) q s)
    _ = _ := by simp

variable {G K : Family (Fin 14)} {B : Finset (Fin 14)}

theorem pin_charge (d : (layer (Fin 14) 3 \ G).card = 80)
    (lim : Limited 21 (simplices G 3)) (sz : Uniform 4 K) (pk : Packed K) (size : K.card = 91) :
    (∑ T ∈ K, wt (layer (Fin 14) 3 \ G) T) ≤ 10 := by
  have t := sum_congr (s₁:=K) rfl (fun T h => zero_wt G T (sz T h))
  rw [sum_add_distrib,sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    sum_const,smul_eq_mul] at t
  have n := pack_charge sz pk (comp_uniform G)
  have a : (K ∩ simplices G 3).card ≤ 21 := by
    refine lim _ inter_subset_right ?_
    intro X x Y y
    exact pk _ (mem_inter.mp x).1 _ (mem_inter.mp y).1
  omega

theorem pinned_wt (d : (layer (Fin 14) 3 \ G).card = 80)
    (lim : Limited 21 (simplices G 3)) (b : B ∈ dark (layer (Fin 14) 3 \ G))
    (e : Equiv.Perm (Fin 14)) (p : e ∈ pinned seed B) :
    (∑ T ∈ distant B (layer (Fin 14) 4),
      if T ∈ ren e blocksFourteen then wt (layer (Fin 14) 3 \ G) T else 0) ≤ 7 := by
  let R := ren e blocksFourteen
  let E := layer (Fin 14) 3 \ G
  have g : Good e univ := e.injective.injOn
  have ins : Inside univ blocksFourteen := fun _ _ => subset_univ _
  obtain ⟨c,u,q⟩ := blocksFourteen_spec
  have a := pin_charge d lim (g.uniform ins u) (g.pack ins q) ((g.row_count ins).trans c)
  have z : B ∈ R := by
    rw [←(mem_filter.mp p).2]
    exact mem_image_of_mem (image e) seed_mem
  have h : wt E B = 3 := by rw [wt,show (subrows E B).card = 4 from (mem_filter.mp b).2]
  have sub : (distant B (layer (Fin 14) 4) ∩ R) ⊆ R.erase B := by
    intro T t
    obtain ⟨v,r⟩ := mem_inter.mp t
    refine mem_erase.mpr ⟨?_,r⟩
    rintro rfl
    have := (mem_filter.mp v).2
    rw [inter_self,dark_uniform _ _ b] at this
    exact (by decide : ¬ 4 ≤ 2) this
  have l := sum_le_sum_of_subset_of_nonneg (f:=wt E) sub (fun _ _ _ => Nat.zero_le _)
  rw [←sum_filter,filter_mem_eq_inter]
  change (∑ T ∈ R, wt E T) ≤ 10 at a
  rw [←add_sum_erase R _ z,h] at a
  exact l.trans (by omega)

end Missing

end Sauer.Links
