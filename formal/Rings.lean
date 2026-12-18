import Pinned

/- Conditional block frequencies from the three intersection sizes. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def ringAt (T : Finset α) (F : Family α) (k : ℕ) :=
  F.filter fun X => (T ∩ X).card = k

theorem ring_size (t : T.card = 4) (n : Fintype.card α = 14) (k : ℕ) :
    (ringAt T (layer α 4) k).card ≤ (Nat.choose 4 k) * (Nat.choose 10 (4-k)) := by
  let A := T.powersetCard k
  let B := (univ \ T).powersetCard (4-k)
  have a : A.card = Nat.choose 4 k := by unfold A;rw [card_powersetCard,t]
  have b : B.card = Nat.choose 10 (4-k) := by
    unfold B
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ T),card_univ,n,t]
  rw [←a,←b,←card_product]
  apply card_le_card_of_injOn (fun X => (T ∩ X, X \ T))
  · intro X h
    obtain ⟨l,e⟩ := mem_filter.mp h
    have := on_layer.mp l
    have z := card_sdiff_add_card_inter X T
    rw [inter_comm] at z
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,e⟩,
      mem_powersetCard.mpr ⟨fun y p => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp p).2⟩,by
        change (X \ T).card = _
        omega⟩⟩
  intro X _ Y _ eq
  have inv : ∀ X : Finset α, (T ∩ X) ∪ (X \ T) = X := by
    intro X
    ext x; simp only [mem_sdiff,mem_union,mem_inter];tauto
  have c := Prod.mk.inj eq
  exact (inv X).symm.trans ((congrArg₂ (· ∪ ·) c.1 c.2).trans (inv Y))

omit [Fintype α] in
theorem ring_move (e : Equiv.Perm α) (h : T.image e = U) :
    ren e (ringAt T D k) = ringAt U (ren e D) k := by
  subst U
  ext V
  simp only [ringAt,ren,mem_image,mem_filter]
  constructor
  · rintro ⟨A,⟨a,b⟩,rfl⟩
    exact ⟨⟨A,a,rfl⟩,(isometry e _ _).trans b⟩
  rintro ⟨⟨A,a,rfl⟩,b⟩
  exact ⟨A,⟨a,(isometry e _ _).symm.trans b⟩,rfl⟩

theorem ring_hits {V : Finset α} (sz : Uniform 4 D) (v : V.card = 4)
    (k : ℕ) (u : (U ∩ V).card = k) :
    (ringAt U (layer α 4) k).card * phits T U D V =
      (pinned T U).card * (ringAt T D k).card := by
  let A := ringAt U (layer α 4) k
  calc
    _ = ∑ _X ∈ A, phits T U D V := by rw [sum_const,smul_eq_mul]
    _ = ∑ X ∈ A, phits T U D X := by
      refine sum_congr rfl ?_
      intro X h
      obtain ⟨x,q⟩ := mem_filter.mp h
      exact same_hits (v.trans (on_layer.mp x).symm) (u.trans q.symm)
    _ = ∑ _e ∈ pinned T U, (ringAt T D k).card := by
      unfold phits
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro e h
      have g : Good e univ := e.injective.injOn
      have incl : ∀ X ∈ ren e D, X ∈ layer α 4 :=
        fun X x => on_layer.mpr (g.uniform (fun _ _ => subset_univ _) sz X x)
      have eq : A ∩ ren e D = ringAt U (ren e D) k := by
        ext X
        simp only [A,ringAt,mem_inter,mem_filter]
        exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨incl X p.1,p.2⟩,p.1⟩⟩
      rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,eq,
        ←ring_move e (mem_filter.mp h).2,g.row_count (fun _ _ => subset_univ _)]
    _ = _ := by rw [sum_const,smul_eq_mul]

def FiberBound (D : Family α) (T : Finset α) :=
  ∀ k : ℕ, k ≤ 2 →
    Nat.choose 4 k * Nat.choose 10 (4-k) ≤ 12 * (ringAt T D k).card

theorem min_hits {V : Finset α} (sz : Uniform 4 D) (v : V.card = 4)
    (u : U.card = 4) (n : Fintype.card α = 14)
    (dist : (U ∩ V).card ≤ 2) (ok : FiberBound D T) :
    (pinned T U).card ≤ 12 * phits T U D V := by
  let k := (U ∩ V).card
  let R := ringAt U (layer α 4) k
  have pos : 0 < R.card := card_pos.mpr ⟨V,mem_filter.mpr ⟨on_layer.mpr v,rfl⟩⟩
  have b : R.card ≤ 12 * (ringAt T D k).card :=
    (ring_size u n k).trans (ok k dist)
  have eq := ring_hits (T:=T) sz v k (U:=U) rfl
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 12 * (ringAt T D k).card * (pinned T U).card := Nat.mul_le_mul_right _ b
    _ = 12 * ((pinned T U).card * (ringAt T D k).card) := by ring
    _ = _ := by rw [←eq];unfold R; ring

end Missing

end Sauer.Links
