import Threshold

/- Fourteen vertices, Lemma 3. Extending an inexpensive matching then deleting it. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem grow_long (sz : Uniform 3 F) (low : UpToNine α) (high : 2*nup F < tau 2 F)
    (long : nup F ≤ M.card + 10) (sub : M ⊆ F) (pk : Packed M)
    (pay : tau 2 (near F M) ≤ 2*M.card+2) :
    ∃ P, M ⊆ P ∧ MaximalSize F P := by
  let R := F \ near F M
  have eq : nup F ≤ M.card + nup R := by
    by_contra! a
    have sr : Uniform 3 R := fun _ t => sz _ (mem_sdiff.mp t).1
    have hs : Uniform 3 (near F M) := fun _ h => sz _ (near_sub h)
    have short := (paid_iff sr).mp (low _ sr (nup_bound.mpr (by omega)))
    have all : F ⊆ near F M ∪ R := by
      intro T t
      by_cases x : T ∈ near F M
      · exact mem_union_left _ x
      exact mem_union_right _ (mem_sdiff.mpr ⟨t,x⟩)
    have := tau_join hs sr all
    omega
  obtain ⟨N,n⟩ := pack_exists R
  have sep := near_apart.mono (Subset.refl M) n.1
  refine ⟨M ∪ N,subset_union_left,union_subset sub (n.1.trans sdiff_subset),
    sep.combine pk n.2.1,?_⟩
  intro X x y
  rw [card_union_of_disjoint sep.disjoint]
  rw [max_nup n] at eq
  exact (nup_ge x y).trans eq

def StableAt (p : ℕ) (G : Family α) : Prop :=
  ∀ J ⊆ G, Packed J → (tau 1 (G \ J) ≤ J.card + 2 ∨ J.card = 1) → p ≤ J.card + 10 →
    ∃ K ⊆ G, J ⊆ K ∧ Packed K ∧ LinkRigidFrom 1 (p-9) (G \ K)

theorem Expensive.stable (x : Expensive F) (low : UpToNine α) (v : α) :
    StableAt (nup F) (Link v F) := by
  intro M sub pk cheap long
  have pm : M.image (insert v) ⊆ F :=
    image_subset_iff.mpr fun _ h => (at_link.mp (sub h)).2
  have pay := cone_price x.sz sub cheap
  obtain ⟨P,w,m⟩ := grow_long x.sz low x.high (by rw [cone_size sub];exact long)
    pm (cone_pack sub pk) (by rwa [cone_size sub])
  refine ⟨Link v P, link_sub m.1,?_,link_packed m.2.1,?_⟩
  · intro U u
    exact at_link.mpr ⟨(at_link.mp (sub u)).1,w (mem_image_of_mem (insert v) u)⟩
  have su : Uniform 3 (F \ P) := fun _ h => x.sz _ (mem_sdiff.mp h).1
  have lt : nup (F \ P) ≤ nup F := nup_mono sdiff_subset
  have fail : 2 * nup (F \ P) < tau 2 (F \ P) := by have := x.rem P m; omega
  rw [←link_diff]
  apply RigidFrom.lower (forbid_large su fail ?_) su
  intro H h r
  exact low H (fun _ z => su _ (h z)) (nup_bound.mpr (by omega))


end Sauer.Links
