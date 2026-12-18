import DarkBudget

/- Average over permutations carrying one distinguished block to a prescribed position. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

variable {V : Finset α}

theorem fix_set_perm (eq : U.card = V.card) (sub : (T ∩ U).card = (T ∩ V).card) :
    ∃ e : Equiv.Perm α, T.image e = T ∧ U.image e = V := by
  let p := fun x => x ∈ T
  let q := fun x => x ∉ T
  have cnt : (U.subtype p).card = (V.subtype p).card := by
    rw [card_subtype,card_subtype]
    simpa [p,filter_mem_eq_inter,inter_comm] using sub
  have cnt' : (U.subtype q).card = (V.subtype q).card := by
    rw [card_subtype,card_subtype]
    have h := card_sdiff_add_card_inter U T
    have k := card_sdiff_add_card_inter V T
    rw [inter_comm] at h k
    unfold q
    rw [filter_notMem_eq_sdiff,filter_notMem_eq_sdiff]
    omega
  obtain ⟨f,fe⟩ := set_perm cnt
  obtain ⟨g,ge⟩ := set_perm cnt'
  let a := Equiv.sumCompl p
  let e := a.symm.trans ((Equiv.sumCongr f g).trans a)
  have first : ∀ x : {x // p x}, e x.val = (f x).val := by
    intro x
    have he : a.symm x.val = Sum.inl x := a.symm_apply_eq.mpr rfl
    change a ((Equiv.sumCongr f g) (a.symm x.val)) = _
    rw [he];rfl
  have last : ∀ x : {x // q x}, e x.val = (g x).val := by
    intro x
    have he : a.symm x.val = Sum.inr x := a.symm_apply_eq.mpr rfl
    change a ((Equiv.sumCongr f g) (a.symm x.val)) = _
    rw [he];rfl
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ e.injective]),
    eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ e.injective,eq])⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [show e x = _ from first ⟨x,hx⟩]
    exact (f ⟨x,hx⟩).property
  intro y h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  by_cases z : x ∈ T
  · let t : {x // p x} := ⟨x,z⟩
    have b : f t ∈ V.subtype p := fe ▸ mem_image_of_mem f (mem_subtype.mpr hx)
    rw [show e x = _ from first t]
    exact mem_subtype.mp b
  let t : {x // q x} := ⟨x,z⟩
  have b : g t ∈ V.subtype q := ge ▸ mem_image_of_mem g (mem_subtype.mpr hx)
  rw [show e x = _ from last t]
  exact mem_subtype.mp b

theorem move_row (e x : Equiv.Perm α) :
    U.image e ∈ ren (rotate e x) D ↔ U ∈ ren x D := by
  have sub : Good e univ := e.injective.injOn
  simp only [ren, mem_image]
  constructor
  · rintro ⟨Y,y,s⟩
    refine ⟨Y,y,?_⟩
    apply sub.row_eq (subset_univ _) (subset_univ _)
    rw [image_image]
    exact s
  · rintro ⟨Y,y,rfl⟩
    exact ⟨Y,y,by rw [image_image]; rfl⟩

omit [Fintype α] in
theorem isometry (e : Equiv.Perm α) (T U : Finset α) :
    (T.image e ∩ U.image e).card = (T ∩ U).card := by
  rw [←image_inter _ _ e.injective,card_image_of_injective _ e.injective]

def pinned (T U : Finset α) := (univ : Finset (Equiv.Perm α)).filter fun e : Equiv.Perm α => T.image e = U

theorem pinned_ne (eq : T.card = U.card) : (pinned T U).Nonempty := by
  obtain ⟨e,h⟩ := set_perm eq
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def phits (T U : Finset α) (D : Family α) (X : Finset α) :=
  ∑ e ∈ pinned T U, if X ∈ ren e D then 1 else 0

theorem same_hits {X Y : Finset α} (eq : X.card = Y.card)
    (sub : (U ∩ X).card = (U ∩ Y).card) :
    phits T U D X = phits T U D Y := by
  obtain ⟨e,u,rfl⟩ := fix_set_perm eq sub
  unfold phits pinned
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (rotate e)
  intro x
  have a : T.image (rotate e x) = U ↔ T.image x = U := by
    have f : T.image (rotate e x) = (T.image x).image e := by rw [image_image];rfl
    have g : Good e univ := e.injective.injOn
    rw [f]
    exact ⟨fun z => g.row_eq (subset_univ _) (subset_univ _) (z.trans u.symm),fun z => by rwa [z]⟩
  simp only [move_row,a]

end Missing

end Sauer.Links
