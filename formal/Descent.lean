import Twenty

/- Descent for a possible ten-row obstruction. Compare Minimal and ConnectedRows. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- A descent in packing number suffices here. No minimality in the number
    of triples is imposed on the family that remains after deleting a packing. -/
structure Descent (F : Family α) : Prop where
  sz : Uniform 3 F
  nr : NoReduction 2 F
  small : ∀ H ⊆ F, nup H < nup F → Paid 2 H

theorem Descent.neighbourhood (h : Descent F) (sub : M ⊆ F) (pk : Packed M) (ne : M.Nonempty)
    (u : Uniform 2 C) (price : C.card ≤ 2*M.card)
    (cover : ∀ T ∈ F, ∀ U ∈ M, Touch U T → Pays C T) : False := by
  apply (h.nr _ sub pk ne).not_ge
  refine tau_le ⟨C,u,?_,price⟩
  intro T t
  obtain ⟨a,U,b,c⟩ := near_iff.mp t
  exact cover _ a _ b c

theorem Descent.one (h : Descent F) (t : T ∈ F) {A B : Finset α}
    (a : A.card = 2) (b : B.card = 2)
    (cover : ∀ P ∈ F, Touch T P → A ⊆ P ∨ B ⊆ P) : False := by
  apply h.neighbourhood (singleton_subset_iff.mpr t) (by simp [Packed]) (singleton_nonempty _) (C:={A,B})
  · intro E x
    simp only [mem_insert,mem_singleton] at x
    rcases x with rfl|rfl <;> assumption
  · have l := card_insert_le A {B}
    rw [card_singleton] at l ⊢
    omega
  intro P p X x w
  rw [mem_singleton.mp x] at w
  rcases cover _ p w with l|l
  · exact ⟨A,by simp,l⟩
  exact ⟨B,by simp,l⟩

theorem Descent.two_tips (h : Descent F) (t : T ∈ F)
    {x y : α} (xt : x ∈ T) (yt : y ∈ T) :
    ∃ P ∈ F, x ∈ P ∧ y ∈ P ∧ P ≠ T := by
  by_contra denial
  apply h.one t (A:=T.erase x) (B:=T.erase y)
  · rw [card_erase_of_mem xt,h.sz _ t]
  · rw [card_erase_of_mem yt,h.sz _ t]
  intro P p k
  by_cases a : x ∈ P
  · by_cases b : y ∈ P
    · have eq : P = T := Classical.byContradiction fun n => denial ⟨P,p,a,b,n⟩
      subst P; exact .inl (erase_subset _ _)
    exact .inr (k.side yt b)
  exact .inl (k.side xt a)

theorem Descent.bridge (h : Descent F) (m : MaximalSize F M) (a : H ⊂ M) (ne : H.Nonempty) :
    ∃ V ∈ M \ H, ∃ x ∈ V, x ∈ pts H := by
  obtain ⟨W,w,wn⟩ := exists_of_ssubset a
  have sm : near F H ⊂ F := by
    refine ⟨near_sub,?_⟩
    intro g
    obtain ⟨P,p,t⟩ := (near_iff.mp (g (m.1 w))).2
    exact wn (m.2.1 P (a.1 p) W w t ▸ p)
  have outside : Packed (M \ H) := fun _ x _ y =>
    m.2.1 _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1
  obtain ⟨L,l⟩ := pack_exists (near F H)
  have cross : ∃ V ∈ M \ H, ∃ X ∈ L, Touch V X := by
    by_contra! deny
    have sep : Apart (M \ H) L := deny
    have b := m.2.2 _ (union_subset (sdiff_subset.trans m.1) (l.1.trans sm.1))
      (sep.combine outside l.2.1)
    rw [card_union_of_disjoint sep.disjoint,card_sdiff_of_subset a.1] at b
    have lim : nup (near F H) ≤ H.card := by
      rw [max_nup l]
      omega
    have step : nup (near F H) < nup F :=
      lim.trans_lt (by rw [max_nup m]; exact card_lt_card a)
    have pay := (paid_iff (show Uniform 3 (near F H) from fun _ j => h.sz _ (sm.1 j))).mp
      (h.small _ sm.1 step)
    have bad := h.nr _ (a.1.trans m.1) (fun _ x _ y => m.2.1 _ (a.1 x) _ (a.1 y)) ne
    omega
  obtain ⟨V,v,X,x,t⟩ := cross
  obtain ⟨P,p,j⟩ := (near_iff.mp (l.1 x)).2
  have ix := h.sz X (sm.1 (l.1 x))
  obtain ⟨A,u,r,s⟩ := t.symm.common (k:=2) ix
  obtain ⟨B,k,y,z⟩ := j.symm.common (k:=2) ix
  have pos : 0 < (A ∩ B).card := by
    have := card_union_add_card_inter A B
    have := card_le_card (union_subset r y)
    omega
  obtain ⟨x',l⟩ := card_pos.mp pos
  exact ⟨V,v,x',s (mem_inter.mp l).1,point_iff.mpr ⟨_,p,z (mem_inter.mp l).2⟩⟩

theorem Descent.connected_size (h : Descent F) (m : MaximalSize F M) :
    (pts M).card ≤ 2*M.card+1 := by
  classical
  rcases M.eq_empty_or_nonempty with emp|ne
  · simp [emp,pts]
  let S := M.powerset.filter fun R => R.Nonempty ∧ (pts R).card ≤ 2*R.card+1
  have non : S.Nonempty := by
    obtain ⟨U,u⟩ := ne
    exact ⟨{U},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),
      singleton_nonempty _,by simp [pts,h.sz _ (m.1 u)]⟩⟩
  obtain ⟨H,j,k⟩ := exists_max_image S Finset.card non
  obtain ⟨sub,hn,bound⟩ := mem_filter.mp j
  have incl := mem_powerset.mp sub
  by_cases eq : H = M
  · rwa [←eq]
  obtain ⟨V,v,x,xv,xh⟩ := h.bridge m (Finset.ssubset_iff_subset_ne.mpr ⟨incl,eq⟩) hn
  obtain ⟨vm,out⟩ := mem_sdiff.mp v
  have g : insert V H ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vm incl),insert_nonempty _ _,?_⟩
    rw [card_insert_of_notMem out,show pts (insert V H) = V ∪ pts H by simp [pts]]
    have pos := card_pos.mpr (show (V ∩ pts H).Nonempty from ⟨x,mem_inter.mpr ⟨xv,xh⟩⟩)
    have sum := card_union_add_card_inter V (pts H)
    have count := h.sz _ (m.1 vm)
    omega
  have := k _ g
  rw [card_insert_of_notMem out] at this
  omega

end Sauer.Links
