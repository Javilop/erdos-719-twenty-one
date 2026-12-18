import AroundTriple

/- Summing the correction through the four faces of a dark block. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

omit [Fintype α] in
theorem inside_count {B : Finset α} (withinB : T ⊆ B) (t : T.card = k) (h : k ≤ l) :
    (supers (B.powersetCard l) T).card = (B.card-k).choose (l-k) := by
  let W := (B \ T).powersetCard (l-k)
  have he : supers (B.powersetCard l) T = W.image (fun U => T ∪ U) := by
    ext U
    constructor
    · intro u
      obtain ⟨v,p⟩ := mem_filter.mp u
      obtain ⟨sub,c⟩ := mem_powersetCard.mp v
      refine mem_image.mpr ⟨U \ T,mem_powersetCard.mpr ⟨sdiff_subset_sdiff
        sub (Subset.refl _),by rw [card_sdiff_of_subset p,t,c]⟩,?_⟩
      exact union_sdiff_of_subset p
    intro u
    obtain ⟨A,a,rfl⟩ := mem_image.mp u
    obtain ⟨s,e⟩ := mem_powersetCard.mp a
    have d : Disjoint T A := disjoint_right.mpr fun _ y => (mem_sdiff.mp (s y)).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset withinB (s.trans sdiff_subset),by rw [card_union_of_disjoint d,t,e];omega⟩,
      subset_union_left⟩
  have inv : ∀ A ∈ W, (T ∪ A) \ T = A := by
    intro A a
    have s := (mem_powersetCard.mp a).1
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨Or.inr b,(mem_sdiff.mp (s b)).2⟩⟩
  have inj : Set.InjOn (fun X => T ∪ X) (↑W : Set (Finset α)) := by
    intro A a B b p
    exact (inv A a).symm.trans ((congrArg (· \ T) p).trans (inv B b))
  rw [he,card_image_of_injOn inj]
  simp [W,card_powersetCard,card_sdiff_of_subset withinB,t]


omit [Fintype α] in
theorem sum_faces (c : T.card = 4) (a : Finset α → ℕ) :
    (∑ A ∈ T.powersetCard 3, ∑ I ∈ A.powersetCard 2, a I) =
    2 * ∑ I ∈ T.powersetCard 2, a I := by
  have t := weighted (T.powersetCard 2) (T.powersetCard 3) a (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at t
  rw [mul_sum]
  have z : ∀ A ∈ T.powersetCard 3, subrows (T.powersetCard 2) A = A.powersetCard 2 := by
    intro A b
    ext I
    simp only [subrows,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powersetCard.mp b).1,h.2⟩,h.1⟩⟩
  calc
    _ = ∑ A ∈ T.powersetCard 3, ∑ I ∈ subrows (T.powersetCard 2) A, a I :=
      sum_congr rfl fun A b => by rw [z A b]
    _ = _ := by
      rw [←t]
      refine sum_congr rfl ?_
      intro I i
      obtain ⟨u,v⟩ := mem_powersetCard.mp i
      rw [inside_count u v (by decide : 2 ≤ 3),c]
      rfl

theorem at_dark (sz : Uniform 3 D) (b : T ∈ dark D) :
    (∑ A ∈ layer α 4, (subrows (T.powersetCard 3) A).card * wt D A) + 12 =
    2 * ∑ I ∈ T.powersetCard 2, deg2 D I := by
  obtain ⟨c,m⟩ := (mem_dark sz).mp b
  have l := sum_congr (s₁:=T.powersetCard 3) rfl (fun A h => around_triple sz (m h))
  rw [sum_add_distrib,share,sum_const,smul_eq_mul,card_powersetCard,c,
      sum_faces c] at l
  exact l


end Missing

end Sauer.Links
