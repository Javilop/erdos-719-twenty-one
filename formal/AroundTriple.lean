import DarkEdges

/- The total correction on four-sets through one missing triple. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

omit [Fintype α] in
theorem two_triples (c : T.card = 3) (z : U.card = 3) (n : T ≠ U) :
    (T ∩ U).card ≤ 2 := by
  by_contra! h
  exact n ((eq_of_subset_of_card_le inter_subset_left (c.le.trans h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (z.le.trans h)))

theorem common_ext (c : T.card = 3) (z : U.card = 3) (n : T ≠ U) :
    (supers (supers (layer α 4) T) U).card = (subrows (T.powersetCard 2) U).card := by
  have t := two_triples c z n
  have r : supers (supers (layer α 4) T) U = supers (layer α 4) (T ∪ U) := by
    ext E
    simp [supers,union_subset_iff,and_assoc]
  have s : subrows (T.powersetCard 2) U = (T ∩ U).powersetCard 2 := by
    ext E
    simp [subrows,mem_powersetCard,subset_inter_iff,and_assoc,and_comm]
  rw [r,s,card_powersetCard]
  have q := card_union_add_card_inter T U
  by_cases a : (T ∩ U).card = 2
  · rw [a,Nat.choose_self,extensions (show (T ∪ U).card = 4 by omega) le_rfl]
    simp
  rw [Nat.choose_eq_zero_of_lt (by omega),card_eq_zero]
  ext X
  simp only [supers,mem_filter,on_layer,notMem_empty,iff_false]
  intro h
  have := card_le_card h.2
  omega

theorem around_triple (sz : Uniform 3 D) (t : T ∈ D) :
    (∑ B ∈ supers (layer α 4) T, wt D B) + 3 =
      ∑ I ∈ T.powersetCard 2, deg2 D I := by
  let K := supers (layer α 4) T
  have s : (∑ B ∈ K, wt D B) + K.card = ∑ B ∈ K, (subrows D B).card := by
    conv_lhs => rhs; rw [←mul_one K.card,←smul_eq_mul,←sum_const (s:=K) (b:=1)]
    rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    intro B b
    have z := card_pos.mpr (show (subrows D B).Nonempty from
      ⟨T,mem_filter.mpr ⟨t,(mem_filter.mp b).2⟩⟩)
    unfold wt
    omega
  rw [←incidence] at s
  rw [←add_sum_erase D _ t] at s
  have e : supers K T = K := by
    ext X
    exact mem_filter.trans ⟨And.left,fun x => ⟨x,(mem_filter.mp x).2⟩⟩
  rw [e] at s
  have h : (∑ U ∈ D.erase T, (supers K U).card) =
      ∑ U ∈ D.erase T, (subrows (T.powersetCard 2) U).card := by
    refine sum_congr rfl ?_
    intro U u
    exact common_ext (sz _ t) (sz _ (mem_erase.mp u).2) (Ne.symm (mem_erase.mp u).1)
  have f : subrows (T.powersetCard 2) T = T.powersetCard 2 := by
    ext X
    exact mem_filter.trans ⟨And.left,fun x => ⟨x,(mem_powersetCard.mp x).1⟩⟩
  unfold deg2
  rw [incidence,←add_sum_erase D _ t,f,card_powersetCard,sz T t,show Nat.choose 3 2 = 3 by decide]
  rw [h] at s
  change (∑ B ∈ K, wt D B) + 3 = _
  omega

end Missing

end Sauer.Links
