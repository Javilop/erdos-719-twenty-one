import Short21

/- Seventy or seventy-two triples in a link on at most twelve points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {A : Family (Fin 12)}

/-- Up to three missing pairs may always be moved to one side. -/
theorem Costly.order11 (x : Costly A) (n : (pts A).card = 11)
    (low : 11 ≤ nup A) :
    nup A ≤ 12 ∧ 31 + 2*nup A ≤ (shadow A).card := by
  have p := x.high
  have h := missing_size x.sz
  rw [n,show Nat.choose 11 2 = 55 by decide] at h
  have lim := six_side x.sz (by omega) (k:=min 3 (missingPairs A).card)
    (min_le_left _ _) (min_le_right _ _)
  rw [n,show Nat.choose (11-6) 2 = 10 by decide] at lim
  omega

theorem Costly.at_eleven (x : Costly A) (i : Inputs21) (d : Table A)
    (c : (pts A).card ≤ 12) (p : nup A = 11) : 72 ≤ A.card := by
  have o := x.order
  have b := d.line x.sz 2 0 1 0 (by
    intro q g f h _
    simpa using f.first p.le (by omega))
  by_cases n : (pts A).card = 11
  · have := x.order11 n p.ge
    by_cases e : (shadow A).card = 53
    · exact x.just_two d i n p e
    omega
  have := x.shadow12 d i.shadow12 (by omega) (.inl p)
  omega

theorem Costly.at_twelve (x : Costly A) (i : Inputs21) (d : Table A)
    (c : (pts A).card ≤ 12) (p : nup A = 12) : 70 ≤ A.card := by
  have o := x.order
  have b := d.line x.sz 13 0 6 17 (by
    intro q g f h _
    have t := f.five
    have l := f.second p.le
    have k := f.third (by omega) (by omega)
    by_cases j : 6 ≤ q
    · have := l j (by omega)
      omega
    omega)
  by_cases n : (pts A).card = 11
  · have := x.order11 n (by omega)
    omega
  have := x.shadow12 d i.shadow12 (by omega) (.inr p)
  omega

/-- The slightly weaker greedy density estimate is already enough at 13.
    At 14 three absent pairs are impossible by the six-point cut. -/
theorem Costly.above_twelve (x : Costly A) (d : Table A)
    (c : (pts A).card ≤ 12) (p : 13 ≤ nup A) : 70 ≤ A.card := by
  have n : (pts A).card = 12 := by
    have := x.order
    by_contra y
    have := x.order11 (by omega) (by omega)
    omega
  have f := x.high
  have e := missing_size x.sz
  rw [n,show Nat.choose 12 2 = 66 by decide] at e
  have cut := d.density x.sz (by omega)
  by_cases t : nup A = 13
  · have := d.line x.sz 2 0 1 2 (by
      intro q g a h _
      simpa using a.third t.le (by omega))
    omega
  have k := six_side x.sz (by omega) (k:=min 3 (missingPairs A).card)
    (min_le_left _ _) (min_le_right _ _)
  rw [n,show Nat.choose (12-6) 2 = 15 by decide] at k
  have lim : 64 ≤ (shadow A).card ∧ nup A ≤ 14 := by omega
  have := d.line x.sz 2 0 1 4 (by
    intro q g a h j
    have z := j c
    simpa using a.fourth lim.2 (by omega) (by omega))
  omega

theorem Costly.bound21 (x : Costly H) (i : Inputs21) (s : (pts H).card ≤ 12) :
    70 ≤ H.card ∧ (nup H = 11 → 72 ≤ H.card) := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) s
  have y := x.move g
  have t := y.table (Or.inl rfl) (nine_transfer i.nine) i.del
  have c : (pts (ren f H)).card ≤ 12 := by rwa [g.support]
  have low := y.eleven i.nine i.tenRemoval
  rw [←g.row_count inside_pts,←g.nup_eq]
  have a := y.at_eleven i t c
  have b := y.at_twelve i t c
  have e := y.above_twelve t c
  omega

end Sauer.Links
