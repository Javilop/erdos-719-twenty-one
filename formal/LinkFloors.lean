import DeletionTable

/- Linear minorants of the table replace enumeration of degree sequences in Lemma 6. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

omit [LinearOrder α] in
theorem pairs_cap {S : Finset α} (sz : Uniform 2 H) (ins : Inside S H) :
    H.card ≤ S.card.choose 2 := by
  rw [← card_powersetCard]
  exact card_le_card fun T t => mem_powersetCard.mpr ⟨ins _ t,sz T t⟩

theorem point_deletion (sz : Uniform 3 H) (p : v ∈ pts H) (w : (pts H).card ≤ 12) :
    (shadow H).card ≤ (pts (Link v H)).card + 55 := by
  let G := shadow H
  have ins : Inside ((pts H).erase v) (GreedyCut.removePoint v G) := by
    intro T t x z
    obtain ⟨u,n⟩ := mem_filter.mp t
    have q : x ∈ pts (shadow H) := inside_pts _ u z
    rw [shadow_order sz] at q
    exact mem_erase.mpr ⟨fun h => n (h ▸ z),q⟩
  have a := pairs_cap (fun _ z => uniform_shadow H _ (mem_filter.mp z).1) ins
  rw [card_erase_of_mem p] at a
  have b := a.trans (Nat.choose_le_choose 2 (show (pts H).card-1 ≤ 11 by omega))
  rw [show Nat.choose 11 2 = 55 by decide] at b
  have c := GreedyCut.removePoint_card (uniform_shadow H) v
  rw [GreedyCut.deg_link (uniform_shadow H),degree_eq] at c
  change (GreedyCut.removePoint v (shadow H)).card ≤ 55 at b
  omega

/-- Summation of a linear minorant of the graph table. -/
theorem Table.line (d : Table H) (sz : Uniform 3 H) (a b c e : ℕ)
    (fn : ∀ q g : ℕ, Floors (nup H) q g → q < (pts H).card →
      ((pts H).card ≤ 12 → (shadow H).card ≤ q + 55) → a*q+b ≤ c*g+e) :
    a*(2*(shadow H).card) + (pts H).card*b ≤ c*(3*H.card) + (pts H).card*e := by
  have t := sum_le_sum (s:=pts H) (fun v p => fn _ _ (d v p)
    (card_lt_card (link_strict p)) (point_deletion sz p))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_degrees sz,link_card_sum sz,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at t
  exact t

theorem Costly.short (x : Costly H) (d : Table H) (w : (pts H).card ≤ 12)
    (big : 51 ≤ (shadow H).card) : 68 ≤ H.card := by
  have sm : (shadow H).card ≤ 66 := by
    have e := pairs_cap (uniform_shadow H) inside_pts
    rw [shadow_order x.sz] at e
    exact e.trans ((Nat.choose_le_choose 2 w).trans (by decide))
  have p := x.high
  have ord := x.order
  have cut := d.density x.sz (by omega)
  by_cases a : nup H ≤ 11
  · have := d.line x.sz 2 0 1 0 (by
      intro q g f h _
      simpa using f.first a (by omega))
    omega
  by_cases b : nup H = 12
  · have := d.line x.sz 13 0 6 17 (by
      intro q g f h _
      have t := f.five
      have l := f.second b.le
      have k := f.third (by omega) (by omega)
      by_cases j : 6 ≤ q
      · have := l j (by omega)
        omega
      omega)
    omega
  by_cases c : nup H = 13
  · have := d.line x.sz 2 0 1 2 (by
      intro q g f h _
      simpa using f.third c.le (by omega))
    omega
  have e : nup H = 14 := by omega
  have := d.line x.sz 2 0 1 4 (by
    intro q g f h j
    have := j w
    by_cases v : 9 ≤ q
    · simpa using f.fourth e.le v (by omega)
    have := f.middle (by omega) (by omega)
    omega)
  omega

theorem Costly.thirteen (x : Costly H) (d : Table H) (w : (pts H).card = 13) :
    53 ≤ H.card ∧ (nup H ≤ 12 → 64 ≤ H.card) := by
  have o := x.ten
  have p := x.high
  have cut := d.density x.sz w.le
  by_cases a : nup H = 10
  · have := d.line x.sz 2 0 1 0 (by
      intro q g f h _
      by_cases s : q ≤ 11
      · simpa using f.first (by omega) s
      have := f.full_a a.le (by omega)
      omega)
    omega
  by_cases b : nup H = 11
  · have := d.line x.sz 11 15 7 0 (by
      intro q g f h _
      by_cases s : q ≤ 11
      · have := f.first b.le s
        have := f.five
        omega
      have := f.full_b (by omega) (by omega)
      omega)
    omega
  by_cases c : nup H = 12
  · have := d.line x.sz 13 0 7 9 (by
      intro q g f h _
      by_cases s : q ≤ 11
      · have := f.third (by omega) s
        have := f.five
        omega
      have := f.full_b c.le (by omega)
      omega)
    omega
  have := d.line x.sz 1 3 1 0 (by
    intro q g f _ _
    simpa using f.base)
  omega


end Sauer.Links
