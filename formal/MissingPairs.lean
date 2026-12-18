import Twenty

/- Complement pairs and balanced cuts on eleven and twelve vertices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def missingPairs (H : Family α) := (pts H).powersetCard 2 \ shadow H

theorem missing_size (sz : Uniform 3 H) :
    (missingPairs H).card + (shadow H).card = (pts H).card.choose 2 := by
  have sub : shadow H ⊆ (pts H).powersetCard 2 := by
    intro T t
    exact mem_powersetCard.mpr ⟨by rw [←shadow_order sz]; exact inside_pts _ t,
      uniform_shadow H _ t⟩
  have h := card_le_card sub
  rw [missingPairs,card_sdiff_of_subset sub,Nat.sub_add_cancel h,card_powersetCard]

theorem missing_info (p : M ⊆ missingPairs H) :
    Uniform 2 M ∧ pts M ⊆ pts H ∧ (pts M).card ≤ 2*M.card := by
  have u : Uniform 2 M := fun _ h => (mem_powersetCard.mp (mem_sdiff.mp (p h)).1).2
  refine ⟨u,?_,?_⟩
  · intro x y
    obtain ⟨T,t,z⟩ := point_iff.mp y
    exact (mem_powersetCard.mp (mem_sdiff.mp (p t)).1).1 z
  have a : (pts M).card ≤ ∑ T ∈ M, T.card := card_biUnion_le
  have y := sum_congr (s₁:=M) rfl u
  rw [y,sum_const,smul_eq_mul,mul_comm] at a
  exact a

/-- Place both ends of each of at most three absent pairs on the six-point side. -/
theorem six_side (sz : Uniform 3 H) (n : 6 ≤ (pts H).card) {k : ℕ}
    (few : k ≤ 3) (exist : k ≤ (missingPairs H).card) :
    tau 2 H + k ≤ 15 + ((pts H).card-6).choose 2 := by
  obtain ⟨M,p,q⟩ := exists_subset_card_eq exist
  obtain ⟨u,s,r⟩ := missing_info p
  obtain ⟨A,b,d,z⟩ := exists_subsuperset_card_eq s (by omega : (pts M).card ≤ 6) n
  let B := pts H \ A
  let G := internalEdges (shadow H) A
  have inc : G ∪ M ⊆ A.powersetCard 2 ∪ B.powersetCard 2 := by
    intro P h
    rcases mem_union.mp h with i|i
    · obtain ⟨t,a|a⟩ := mem_filter.mp i
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨a,uniform_shadow H _ t⟩)
      refine mem_union_right _ (mem_powersetCard.mpr ⟨?_,uniform_shadow H _ t⟩)
      have v : P ⊆ pts H := by rw [←shadow_order sz]; exact inside_pts _ t
      exact fun _ y => mem_sdiff.mpr ⟨v y,disjoint_left.mp a y⟩
    exact mem_union_left _ (mem_powersetCard.mpr ⟨(inside_pts _ i).trans b,u _ i⟩)
  have dis : Disjoint G M := by
    exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp (p t)).2 (mem_filter.mp h).1
  have r := (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis,q,card_powersetCard,card_powersetCard,z,
    show B.card = (pts H).card-6 by unfold B;rw [card_sdiff_of_subset d,z],
    show Nat.choose 6 2 = 15 by decide] at r
  exact (Nat.add_le_add_right (shadow_cut sz A) k).trans r

theorem missing_degree (v0 : v ∈ pts (missingPairs H)) (n : (pts H).card = 11) :
    (pts (Link v H)).card ≤ 9 := by
  obtain ⟨T,t,a⟩ := point_iff.mp v0
  obtain ⟨r,o⟩ := mem_sdiff.mp t
  obtain ⟨s,u⟩ := mem_powersetCard.mp r
  have b : Disjoint (pts (Link v H)) T := by
    apply disjoint_left.mpr
    intro x h z
    obtain ⟨w,Y,y,q,p⟩ := seen_link.mp h
    have e : ({v,x} : Finset α) = T := by
      apply eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr z))
      simp [u,w]
    exact o (mem_shadow.mpr ⟨Y,y,by rw [←e];exact insert_subset q (singleton_subset_iff.mpr p),u⟩)
  have bound := card_le_card (union_subset (link_strict (s a)).1 s)
  rw [card_union_of_disjoint b,u,n] at bound
  omega

end Sauer.Links
