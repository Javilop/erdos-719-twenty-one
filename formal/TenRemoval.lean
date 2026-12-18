import DescentTrails

/- Section 2. Transfer the deletion inequality to arbitrary point types. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- The ten-row input lives on a fixed alphabet of 21 points. It concerns a
    cover only after removal of some maximum packing, not the ordinary cover. -/
def TenDeletionCheck : Prop :=
  ∀ A : Family (Fin 21), Uniform 3 A → nup A = 10 → NoReduction 2 A →
    (∃ M, MaximalSize A M ∧ pts A = pts M) →
    ∃ P, MaximalSize A P ∧ tau 2 (A \ P) ≤ 20

theorem Expensive.descent (x : Expensive H) (low : UpToNine α) (p : nup H = 10) :
    Descent H := by
  have sm : ∀ A ⊆ H, nup A < nup H → Paid 2 A :=
    fun A s r => low A (fun _ z => x.sz _ (s z)) (nup_bound.mpr (by omega))
  exact ⟨x.sz,forbid x.sz x.high sm,sm⟩

theorem Expensive.eleven (x : Expensive H) (nine : NineCheck) (ten : TenDeletionCheck) :
    11 ≤ nup H := by
  by_contra! h
  have p : nup H = 10 := by have := x.ten; omega
  have lim := (x.descent (nine_transfer nine) p).support_bound
  obtain ⟨f,g⟩ := assign (by decide : 0 < 21) (show (pts H).card ≤ 21 by omega)
  have y := x.move g
  have q : nup (ren f H) = 10 := g.nup_eq.trans p
  have d := y.descent (nine_transfer nine) q
  obtain ⟨M,m⟩ := best_exists (ren f H)
  obtain ⟨P,w,t⟩ := ten _ y.sz q d.nr ⟨M,m.m,d.spanning m⟩
  have := y.rem P w
  omega

/-- Theorem 1 of the paper. -/
theorem remove_ten (nine : NineCheck) (ten : TenDeletionCheck)
    (A : Family α) (sz : Uniform 3 A) (limit : Limited 10 A) :
    ∃ P, MaximalSize A P ∧ tau 2 (A \ P) ≤ 2*nup A := by
  have cap := nup_bound.mp limit
  by_cases a : nup A ≤ 9
  · obtain ⟨P,p⟩ := pack_exists A
    exact ⟨P,p,(tau_mono sdiff_subset sz).trans
      ((paid_iff sz).mp (nine_transfer nine A sz (nup_bound.mpr a)))⟩
  by_contra! h
  have x : Expensive A := ⟨sz,by omega,h⟩
  exact cap.not_gt (x.eleven nine ten)

end Sauer.Links
