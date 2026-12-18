import FirstFail

/- Moving a triple link to a bounded alphabet without losing irreducibility. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {β : Type*} [LinearOrder β] {f : α → β}

theorem NoReduction.move (a : NoReduction r H) (sz : Uniform (r+1) H)
    (g : Good f (pts H)) : NoReduction r (ren f H) := by
  intro R sub pk ne
  obtain ⟨p,q,e⟩ := from_renamed g sub pk
  have pos := card_pos.mpr ne
  have nr := a _ p q (card_pos.mp (by omega))
  rw [e] at nr
  have un : Uniform (r+1) (near (ren f H) R) :=
    fun _ t => g.uniform inside_pts sz _ (near_sub t)
  obtain ⟨C,u,h,l⟩ := tau_witness (r:=r) un
  have use : ∀ X ∈ near H (orig f H R), Pays C (X.image f) := by
    intro X x
    obtain ⟨hx,Y,y,t⟩ := near_iff.mp x
    obtain ⟨hy,o⟩ := mem_filter.mp y
    exact h _ (near_iff.mpr ⟨mem_image_of_mem (image f) hx,_,o,
      (g.contacts (inside_pts _ hy) (inside_pts _ hx)).mpr t⟩)
  obtain ⟨D,d,c,ds⟩ := pull_cover g u _ near_sub use
  exact nr.trans_le (tau_le ⟨D,d,c,ds.trans l⟩)

structure Costly (H : Family α) : Prop extends Expensive H where
  irr : NoReduction 2 H

theorem FirstFailure.costly (h : FirstFailure F) (low : UpToNine α) (p : v ∈ pts F) :
    Costly (Link v F) :=
  ⟨h.expensive low p, NoLinkReduction.weak (at_link_size h.sz) (h.rigid.lower h.sz v)⟩

theorem Costly.move (x : Costly H) (g : Good f (pts H)) :
    Costly (ren f H) :=
  ⟨x.toExpensive.move g,x.irr.move x.sz g⟩

theorem Costly.order (x : Costly H) : 11 ≤ (pts H).card := by
  by_contra! less
  have := pair_bisect x.sz (by omega)
  have := x.ten
  have := x.high
  omega

theorem Costly.price (x : Costly H) : 21 ≤ tau 2 H := by
  have := x.ten
  have := x.high
  omega


end Sauer.Links
