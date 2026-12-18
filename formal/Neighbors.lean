import Nineteen

/- A simple graph in the link notation used by the paper. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace GreedyCut
variable {x y : α} {S : Finset α}

def removePoint (x : α) (F : Family α) := F.filter fun T => x ∉ T

def adj (F : Family α) (v : α) := pts (Link v F)

def deg (F : Family α) (v : α) := (adj F v).card

theorem mem_adj (sz : Uniform 2 F) : y ∈ adj F x ↔ x ≠ y ∧ ({x,y} : Finset α) ∈ F := by
  rw [adj,seen_link]
  constructor
  · rintro ⟨a,T,t,u,z⟩
    have eq : ({x,y} : Finset α) = T := by
      exact eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr z))
        (by rw [sz _ t,card_insert_of_notMem (by simpa using a),card_singleton])
    exact ⟨a,eq.symm ▸ t⟩
  rintro ⟨a,t⟩
  exact ⟨a,_,t,mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩

theorem adj_sub (ins : Inside S F) (x : α) : adj F x ⊆ S.erase x := by
  intro y h
  obtain ⟨n,T,t,_,z⟩ := seen_link.mp h
  exact mem_erase.mpr ⟨Ne.symm n,ins _ t z⟩

theorem lost (sz : Uniform 2 F) (n : x ≠ y) :
    adj (removePoint x F) y = (adj F y).erase x := by
  have us : Uniform 2 (removePoint x F) := fun _ h => sz _ (mem_filter.mp h).1
  ext z
  rw [mem_adj us,mem_erase,mem_adj sz,removePoint,mem_filter]
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨fun ⟨a,b,_,d⟩ => ⟨Ne.symm d,a,b⟩,fun ⟨a,b,d⟩ => ⟨b,d,n,Ne.symm a⟩⟩

theorem deg_link (sz : Uniform 2 F) (x : α) : deg F x = (Link x F).card := by
  have eq : Link x F = (adj F x).image fun t => ({t} : Finset α) := by
    ext E
    constructor
    · intro e
      obtain ⟨y,rfl⟩ := card_eq_one.mp (show E.card = 1 from at_link_size sz _ e)
      exact mem_image_of_mem _ (point_iff.mpr ⟨_,e,mem_singleton_self _⟩)
    intro e
    obtain ⟨y,h,rfl⟩ := mem_image.mp e
    obtain ⟨U,u,p⟩ := point_iff.mp h
    obtain ⟨z,rfl⟩ := card_eq_one.mp (show U.card = 1 from at_link_size sz _ u)
    exact (mem_singleton.mp p).symm ▸ u
  rw [eq,card_image_of_injective]
  · rfl
  · intro a b h
    exact singleton_inj.mp h

theorem removePoint_card (sz : Uniform 2 F) (x : α) :
    (removePoint x F).card + deg F x = F.card := by
  let A := F.filter (fun T => x ∈ T)
  have link : Link x F = A.image fun T => T.erase x := by
    ext U
    constructor
    · intro z
      obtain ⟨n,h⟩ := at_link.mp z
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert n⟩
    intro z
    obtain ⟨T,t,rfl⟩ := mem_image.mp z
    obtain ⟨u,n⟩ := mem_filter.mp t
    exact at_link.mpr ⟨notMem_erase _ _, by rwa [insert_erase n]⟩
  have inj : Set.InjOn (fun T : Finset α => T.erase x) (↑A) := by
    intro X b Y c z
    change X.erase x = Y.erase x at z
    have := congrArg (insert x) z
    rwa [insert_erase (mem_filter.mp b).2,insert_erase (mem_filter.mp c).2] at this
  rw [deg_link sz,link,card_image_of_injOn inj,add_comm]
  exact card_filter_add_card_filter_not (s:=F) (fun T => x ∈ T)

end GreedyCut

end Sauer.Links
