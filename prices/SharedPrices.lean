import TenDependencies

/- For the rank-four and higher conclusions through 21, neither
   LinkGraphCheck nor GraphEightNine is needed. The two shadow
   bounds have separate written proofs in MATCHING-CUTS.md. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.Price
variable {α : Type*} [LinearOrder α]
variable {F H : Family α} {x y : α}

/-- After removing two points, at most 45 pairs remain. -/
theorem remove_two (sz : Uniform 3 H) (n : (pts H).card = 12)
    (a : x ∈ pts H) (b : y ∈ pts H) (ne : x ≠ y) :
    (shadow H).card ≤ (pts (Link x H)).card + (pts (Link y H)).card + 45 := by
  let G := GreedyCut.removePoint x (shadow H)
  have gs : Uniform 2 G := fun _ h => uniform_shadow H _ (mem_filter.mp h).1
  have sub : G ⊆ shadow H := fun _ h => (mem_filter.mp h).1
  have ins : Inside (((pts H).erase x).erase y) (GreedyCut.removePoint y G) := by
    intro T t u h
    obtain ⟨g,ny⟩ := mem_filter.mp t
    obtain ⟨v,nx⟩ := mem_filter.mp g
    have q : u ∈ pts (shadow H) := inside_pts _ v h
    rw [shadow_order sz] at q
    exact mem_erase.mpr ⟨fun e => ny (e ▸ h),mem_erase.mpr ⟨fun e => nx (e ▸ h),q⟩⟩
  have z := pairs_cap (fun _ t => gs _ (mem_filter.mp t).1) ins
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,b⟩),card_erase_of_mem a,n,
      show Nat.choose (12-1-1) 2 = 45 by decide] at z
  change (GreedyCut.removePoint y G).card ≤ 45 at z
  have u := GreedyCut.removePoint_card (uniform_shadow H) x
  rw [GreedyCut.deg_link (uniform_shadow H),degree_eq] at u
  change G.card + _ = _ at u
  have v := GreedyCut.removePoint_card gs y
  rw [GreedyCut.deg_link gs] at v
  have w := card_le_card (link_sub (v:=y) sub)
  rw [degree_eq] at w
  omega

/-- At packing number 12 on twelve points the integer lower bound is 71.
    Two vertices of degree five would leave at most 55 shadow edges. -/
theorem full_twelve (d : Costly H) (t : Table H)
    (n : (pts H).card = 12) (p : nup H = 12) (e : 56 ≤ (shadow H).card) :
    71 ≤ H.card := by
  let S := (pts H).filter fun v => (pts (Link v H)).card = 5
  have b : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x h y k
    obtain ⟨a,u⟩ := mem_filter.mp h
    obtain ⟨c,v⟩ := mem_filter.mp k
    by_contra ne
    have := remove_two d.sz n a c ne
    omega
  have z : ∀ v ∈ pts H, 2*(pts (Link v H)).card ≤
      (Link v H).card + 1 + (if v ∈ S then 1 else 0 : ℕ) := by
    intro v h
    have f := t v h
    have a := f.five
    have l := card_lt_card (link_strict h)
    split
    · have := f.third (by omega) (by omega)
      omega
    · rename_i j
      have ne : (pts (Link v H)).card ≠ 5 := fun q => j (mem_filter.mpr ⟨h,q⟩)
      have := f.second p.le (by omega) (by omega)
      omega
  have c := sum_le_sum z
  have eq : ∑ v ∈ pts H, (if v ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,
      show (pts H).filter (· ∈ S) = S from
        Finset.ext fun _ => mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩]
  rw [←mul_sum,sum_degrees d.sz,sum_add_distrib,sum_add_distrib,link_card_sum d.sz,
    sum_const,smul_eq_mul,n,eq] at c
  omega

/-- The order penalty is one unit of link size, i.e. two units of the score. -/
theorem local_score (nine : NineCheck) (ten : TenDeletionCheck)
    (del : DeletionCheck) (sh : ShadowTwelve) (d : Costly H) (c : (pts H).card ≤ 12) :
    70 ≤ H.card ∧ 167 ≤ 2*H.card + tau 2 H + (if (pts H).card = 11 then 2 else 0) := by
  have high := d.high
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) c
  have z := d.move g
  have t := z.table (Or.inl rfl) (nine_transfer nine) del
  have o := z.order
  have l := z.eleven nine ten
  have r : (pts (ren f H)).card ≤ 12 := by rwa [g.support]
  rw [←g.row_count inside_pts,←g.support]
  rw [←g.nup_eq] at high
  rcases Nat.eq_or_lt_of_le l with p | p
  · have a := t.line z.sz 2 0 1 0 (by
      intro q m h u _
      simpa using h.first (by omega) (by omega))
    split
    · rename_i n
      have := z.order11 n l
      omega
    · have := z.shadow12 t sh (by omega) (.inl p.symm)
      omega
  by_cases u : nup (ren f H) = 12
  · split
    · rename_i n
      have e := z.order11 n l
      have a := t.line z.sz 13 0 6 17 (by
        intro q m h v _
        have := h.five
        have := h.third (by omega) (by omega)
        by_cases j : 6 ≤ q
        · have := h.second u.le j (by omega)
          omega
        omega)
      omega
    · have n : (pts (ren f H)).card = 12 := by omega
      have := z.shadow12 t sh n (.inr u)
      have := full_twelve z t n u (by omega)
      omega
  have := z.above_twelve t r (by omega)
  omega


theorem adjacent_symm (h : x ∈ pts (Link y F)) : y ∈ pts (Link x F) := by
  obtain ⟨z,T,t,a,b⟩ := seen_link.mp h
  exact seen_link.mpr ⟨z.symm,T,t,b,a⟩

theorem self_out (F : Family α) (x : α) : x ∉ pts (Link x F) :=
  fun h => (seen_link.mp h).1 rfl

/-- Among thirteen points with link support at least eleven, the missing
    pairs form a matching. -/
theorem unique_absence (n : (pts F).card = 13) (lo : ∀ u ∈ pts F, 11 ≤ (pts (Link u F)).card)
    {z : α} (p : z ∈ pts F) (a : x ∈ pts F) (b : y ∈ pts F)
    (xz : x ≠ z) (yz : y ≠ z) (r : x ∉ pts (Link z F)) (s : y ∉ pts (Link z F)) :
    x = y := by
  let S := ((pts F).erase z) \ pts (Link z F)
  have ss : pts (Link z F) ⊆ (pts F).erase z := by
    intro w h
    exact mem_erase.mpr ⟨(seen_link.mp h).1.symm,(link_strict p).1 h⟩
  have sm : S.card ≤ 1 := by
    unfold S
    rw [card_sdiff_of_subset ss,card_erase_of_mem p,n]
    have := lo z p
    omega
  exact card_le_one.mp sm _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨xz,a⟩,r⟩)
    _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨yz,b⟩,s⟩)

def shortLinks (F : Family α) := (pts F).filter fun v => (pts (Link v F)).card = 11

/-- An eleven-point link sees all global missing pairs except its own. -/
theorem short_count (n : (pts F).card = 13) (allv : ∀ u ∈ pts F, Costly (Link u F))
    (l : ∀ u ∈ pts F, 11 ≤ nup (Link u F)) : (shortLinks F).card ≤ 6 := by
  by_cases a : (shortLinks F).Nonempty
  · obtain ⟨v,hv⟩ := a
    obtain ⟨p,h⟩ := mem_filter.mp hv
    let V := pts (Link v F)
    let B := missingPairs (Link v F)
    have lo : ∀ u ∈ pts F, 11 ≤ (pts (Link u F)).card :=
      fun u z => (allv u z).order
    have d := allv v p
    have t := six_side d.sz (by omega) (k:=min 3 B.card) (min_le_left _ _) (min_le_right _ _)
    rw [h,show Nat.choose (11-6) 2 = 10 by decide] at t
    have small : B.card ≤ 2 := by
      have := d.high
      have := l v p
      omega
    have b := (missing_info (Subset.refl B)).2.2
    have inc : shortLinks F ⊆ (pts F \ V) ∪ pts B := by
      intro x i
      obtain ⟨u,ux⟩ := mem_filter.mp i
      by_cases vv : x ∈ V
      · have opp : ¬ (pts F).erase x ⊆ pts (Link x F) := by
          intro q
          have e := card_le_card q
          rw [card_erase_of_mem u,n,ux] at e
          omega
        obtain ⟨y,e,miss⟩ := not_subset.mp opp
        obtain ⟨yx,w⟩ := mem_erase.mp e
        have yv : y ≠ v := by
          intro eq
          subst y
          exact miss (adjacent_symm vv)
        have yy : y ∈ V := by
          by_contra f
          have nn := unique_absence n lo w u p yx.symm yv.symm
            (fun j => miss (adjacent_symm j)) (fun j => f (adjacent_symm j))
          exact (seen_link.mp vv).1 nn.symm
        have pair : ({x,y} : Finset α) ∈ B := by
          refine mem_sdiff.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset vv (singleton_subset_iff.mpr yy),by simp [yx.symm]⟩,?_⟩
          intro mem
          obtain ⟨T,g,j,_⟩ := mem_shadow.mp mem
          exact miss (seen_link.mpr ⟨yx.symm,_,(at_link.mp g).2,
            mem_insert_of_mem (j (mem_insert_self _ _)),
            mem_insert_of_mem (j (mem_insert_of_mem (mem_singleton_self _)))⟩)
        exact mem_union_right _ (point_iff.mpr ⟨_,pair,mem_insert_self _ _⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨u,vv⟩)
    have cap := (card_le_card inc).trans (card_union_le _ _)
    have q : V ⊆ pts F := (link_strict p).1
    rw [card_sdiff_of_subset q,n,show V.card = 11 from h] at cap
    omega
  simp [not_nonempty_iff_eq_empty.mp a]

/-- No assumption on links of orders eight and nine, and no use of
    the earlier through-twenty bound. -/
theorem exclude (nine : NineCheck) (ten : TenDeletionCheck)
    (del : DeletionCheck) (sh : ShadowTwelve) (h : FirstFailure F) (cap : nup F ≤ 21) :
    False := by
  have low : UpToNine α := nine_transfer nine
  have lo := h.order low
  have price := h.cost_limit low cap
  have d : ∀ v ∈ pts F, Costly (Link v F) := fun _ p => h.costly low p
  have l : ∀ v ∈ pts F, 11 ≤ nup (Link v F) := fun v p => (d v p).eleven nine ten
  have b : (∑ _v ∈ pts F, 23) ≤ ∑ v ∈ pts F, tau 2 (Link v F) := by
    refine sum_le_sum ?_
    intro v p
    have := (d v p).high
    have := l v p
    omega
  rw [sum_const,smul_eq_mul] at b
  have hi : (pts F).card ≤ 13 := by omega
  have entry : ∀ v ∈ pts F, 70 ≤ (Link v F).card ∧
      167 ≤ 2*(Link v F).card + tau 2 (Link v F) +
        (if (pts (Link v F)).card = 11 then 2 else 0) := by
    intro v p
    have := card_lt_card (link_strict p)
    exact local_score nine ten del sh (d v p) (by omega)
  by_cases a : (pts F).card ≤ 12
  · have dense := sum_le_sum (s:=pts F) fun v p => (entry v p).1
    rw [sum_const,smul_eq_mul,link_card_sum h.sz] at dense
    obtain ⟨c,u,p⟩ := blocksTwelve_spec
    have z := cap_by_blocks (by decide) h.sz a (nup_bound.mpr cap) c (by decide) u p
    rw [show Nat.choose 12 4 = 495 by decide] at z
    omega
  have few := short_count (by omega : (pts F).card = 13) d l
  have loss : (∑ v ∈ pts F, if (pts (Link v F)).card = 11 then 2 else 0 : ℕ) ≤ 12 := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    unfold shortLinks at few
    omega
  have total := sum_le_sum (s:=pts F) fun v p => (entry v p).2
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,link_card_sum h.sz] at total
  obtain ⟨c,u,p⟩ := blocksThirteen_spec
  have z := cap_by_blocks (by decide) h.sz hi (nup_bound.mpr cap) c (by decide) u p
  rw [show Nat.choose 13 4 = 715 by decide] at z
  omega

theorem four (nine : NineCheck) (ten : TenDeletionCheck)
    (del : DeletionCheck) (sh : ShadowTwelve) (A : Family α)
    (sz : Uniform 4 A) (limit : Limited 21 A) : Paid 3 A := by
  induction A using Finset.strongInductionOn with
  | _ F ih =>
    by_contra denial
    have cap := nup_bound.mp limit
    refine exclude nine ten del sh (F:=F) ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr denial),?_⟩ cap
    intro H s a
    have sub : H ⊂ F := ⟨s,fun v => (ne_of_lt a) (congrArg nup (Subset.antisymm s v))⟩
    exact ih H sub (fun _ z => sz _ (s z)) (nup_bound.mpr (by omega))

theorem either_bound (i : Ten.DeletionInputs) (sh : ShadowTwelve)
    (A : Family α) (sz : Uniform 4 A) (limit : Limited 21 A ∨ (pts A).card ≤ 11) :
    Paid 3 A := by
  rcases limit with m|n
  · exact four i.nine i.ten i.del sh A sz m
  exact on_points (nine_pays_ten (nine_transfer i.nine)) sz n

theorem cover_twenty_one (i : Ten.DeletionInputs) (sh : ShadowTwelve)
    {r : ℕ} (hr : 3 ≤ r) (A : Family α) (sz : Uniform (r+1) A) (cap : Limited 21 A) :
    Paid r A :=
  mixed_transfer (either_bound i sh) hr sz (Mixed.by_packing cap)

theorem local_twenty_one (i : Ten.DeletionInputs) (sh : ShadowTwelve)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (H : Finset (Finset (Fin n)))
    (cap : Mixed r 21 11 (simplices H r)) (h : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  corollary (either_bound i sh) hr h cap

theorem global_twenty_one (i : Ten.DeletionInputs) (sh : ShadowTwelve)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (H : Finset (Finset (Fin n)))
    (cap : ∀ M ⊆ simplices H r, Packed M → M.card ≤ 21) (h : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  local_twenty_one i sh r hr n H (Mixed.by_packing cap) h

end Sauer.Links.Price
