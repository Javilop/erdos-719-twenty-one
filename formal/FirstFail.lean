import Nineteen

/- Fourteen vertices, Section 2. A counterexample at the first packing number. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- Only smaller packing numbers are required. The original, possibly
    nonminimal family will be important for counting missing triples. -/
structure FirstFailure (F : Family α) : Prop where
  sz : Uniform 4 F
  fail : 3 * nup F < tau 3 F
  small : ∀ H ⊆ F, nup H < nup F → Paid 3 H

theorem FirstFailure.rigid (h : FirstFailure F) : NoReduction 3 F :=
  forbid h.sz h.fail h.small

theorem FirstFailure.without_rows (h : FirstFailure F) (p : v ∈ pts F)
    (m : MaximalSize (Link v F) M) :
    nup (Link v F) + nup (Residue v F M) ≤ nup F ∧
    3 * nup F + 1 ≤ nup (Link v F) + tau 2 (Link v F \ M) + 3*nup (Residue v F M) := by
  have pr := proper_residue p M
  have ur : Uniform 4 (Residue v F M) := fun _ e => h.sz _ (pr.1 e)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨f,g,a,_⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have mn := nup_ge f g
  obtain ⟨C,c,d,t⟩ := tau_witness (r:=2) (F:=Link v F \ M)
    (fun _ x => at_link_size h.sz _ (mem_sdiff.mp x).1)
  obtain ⟨D,e,y,z⟩ := tau_witness (r:=3) ur
  obtain ⟨U,u⟩ := point_link p
  have pos : 1 ≤ M.card := by
    have := m.2.2 {U} (singleton_subset_iff.mpr u) (by
      intro A x B z _
      exact (mem_singleton.mp x).trans (mem_singleton.mp z).symm)
    simpa using this
  have l := (paid_iff ur).mp (h.small _ pr.1 (by rw [max_nup n]; omega))
  have pay : tau 3 F ≤ C.card + M.card + D.card :=
    tau_le (combine_cost h.sz m.1 c d e y)
  have bad := h.fail
  rw [max_nup n] at l
  rw [max_nup m,max_nup n]
  constructor <;> omega


theorem FirstFailure.expensive (h : FirstFailure F) (low : UpToNine α) (p : v ∈ pts F) :
    Expensive (Link v F) := by
  have ls : Uniform 3 (Link v F) := at_link_size h.sz
  have rem : ∀ P, MaximalSize (Link v F) P →
      2 * nup (Link v F) < tau 2 (Link v F \ P) := by
    intro P m
    obtain ⟨a,b⟩ := h.without_rows p m
    omega
  refine ⟨ls,?_,rem⟩
  obtain ⟨P,m⟩ := pack_exists (Link v F)
  have := (rem P m).trans_le (tau_mono sdiff_subset ls)
  by_contra! a
  exact this.not_ge ((paid_iff ls).mp (low _ ls (nup_bound.mpr (by omega))))


end Sauer.Links
