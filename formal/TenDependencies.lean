import Bridge

/-!
Explicit dependencies of the ten-row search. We use the notation and results of
the original development through Bridge. The final catalogue exclusion, the
finite graph tables and the through-nine input remain separate propositions.
-/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.Ten

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {F G H M N L U : Family α} {S T E P : Finset α} {x y z v : α} {f : α → β}
  {m n : ℕ}

section
/- The additional rows of the graph table at k = p-9 = 1. -/

def Minimum (G : Family α) (d : ℕ) :=
  ∀ x ∈ pts G, d ≤ (Link x G).card

structure K1Bounds (G : Family α) : Prop where
  seven : (pts G).card = 7 → 18 ≤ G.card
  eight : (pts G).card = 8 → 24 ≤ G.card
  nine : (pts G).card = 9 → 19 ≤ G.card
  ten : (pts G).card = 10 → 20 ≤ G.card
  eleven : (pts G).card = 11 → 23 ≤ G.card
  nineThree : (pts G).card = 9 → (∃ x ∈ pts G, (Link x G).card = 3) → 21 ≤ G.card
  tenThree : (pts G).card = 10 → (∃ x ∈ pts G, (Link x G).card = 3) → 23 ≤ G.card

/-- The extra k = 1 input tested in graphs.cpp. Counts use the support. -/
def K1Table : Prop :=
  ∀ G : Family (Fin 21), Uniform 2 G → G.Nonempty → NoLinkReduction 1 G →
    StableAt 10 G → 7 ≤ (pts G).card → (pts G).card ≤ 11 → Minimum G 3 → K1Bounds G

/- Move a graph to its support, independently of the size of the triple family. -/

theorem irreducible_move (sz : Uniform 2 G) (a : NoLinkReduction 1 G)
    (g : Good f (pts G)) : NoLinkReduction 1 (ren f G) := by
  intro R sub pk ne
  obtain ⟨p,q,e⟩ := from_renamed g sub pk
  have pos := card_pos.mpr ne
  have nr := a _ p q (card_pos.mp (by omega))
  rw [e] at nr
  have un : Uniform 2 (near (ren f G) R \ R) :=
    fun _ t => g.uniform inside_pts sz _ (near_sub (mem_sdiff.mp t).1)
  obtain ⟨C,u,h,l⟩ := tau_witness (r:=1) un
  have pay : ∀ X ∈ near G (orig f G R) \ orig f G R, Pays C (X.image f) := by
    intro X x
    obtain ⟨w,nr'⟩ := mem_sdiff.mp x
    obtain ⟨hx,Y,yy,t⟩ := near_iff.mp w
    obtain ⟨hy,o⟩ := mem_filter.mp yy
    exact h _ (mem_sdiff.mpr ⟨near_iff.mpr ⟨mem_image_of_mem (image f) hx,_,o,
      (g.contacts (inside_pts _ hy) (inside_pts _ hx)).mpr t⟩,
      fun i => nr' (mem_filter.mpr ⟨hx,i⟩)⟩)
  obtain ⟨D,d,c,ds⟩ := pull_cover g u _ (sdiff_subset.trans near_sub) pay
  exact nr.trans_le (tau_le ⟨D,d,c,ds.trans l⟩)

theorem stable_move (sz : Uniform 2 G) (a : StableAt 10 G) (g : Good f (pts G)) :
    StableAt 10 (ren f G) := by
  intro R sub pk cheap _
  obtain ⟨p,q,e⟩ := from_renamed g sub pk
  have small : tau 1 (G \ orig f G R) ≤ (orig f G R).card + 2 ∨ (orig f G R).card = 1 := by
    rw [e]
    refine cheap.imp_left (fun h => le_trans ?_ h)
    have un : Uniform 2 (ren f G \ R) :=
      fun _ t => g.uniform inside_pts sz _ (mem_sdiff.mp t).1
    obtain ⟨C,u,w,l⟩ := tau_witness (r:=1) un
    have pay : ∀ X ∈ G \ orig f G R, Pays C (X.image f) := by
      intro X x
      obtain ⟨hx,o⟩ := mem_sdiff.mp x
      exact w _ (mem_sdiff.mpr ⟨mem_image_of_mem (image f) hx,
        fun z => o (mem_filter.mpr ⟨hx,z⟩)⟩)
    obtain ⟨D,d,c,ds⟩ := pull_cover g u _ sdiff_subset pay
    exact tau_le ⟨D,d,c,ds.trans l⟩
  obtain ⟨K,s,j,k,r⟩ := a _ p q small (by omega)
  refine ⟨ren f K,image_mono _ s,?_,g.pack (fun _ z => inside_pts _ (s z)) k,?_⟩
  · intro X u
    obtain ⟨W,w,rfl⟩ := mem_image.mp (sub u)
    exact mem_image_of_mem _ (j (mem_filter.mpr ⟨w,u⟩))
  have eq : ren f G \ ren f K = ren f (G \ K) := by
    ext X
    constructor
    · intro i
      obtain ⟨m,n⟩ := mem_sdiff.mp i
      obtain ⟨W,w,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨w,fun b => n (mem_image_of_mem _ b)⟩)
    intro i
    obtain ⟨W,w,rfl⟩ := mem_image.mp i
    obtain ⟨m,n⟩ := mem_sdiff.mp w
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ m,?_⟩
    intro b
    obtain ⟨V,l,d⟩ := mem_image.mp b
    exact n ((g.row_eq (inside_pts _ (s l)) (inside_pts _ m) d) ▸ l)
  have no : NoLinkReduction 1 (G \ K) := fun M b c d => r M b c d (card_pos.mpr d)
  rw [eq]
  exact fun _ b c d _ => irreducible_move (fun _ h => sz _ (mem_sdiff.mp h).1)
    no (g.sub (pts_mono sdiff_subset)) _ b c d

theorem deletion_at_ten (del : DeletionCheck) (sz : Uniform 2 G)
    (ne : G.Nonempty) (no : NoLinkReduction 1 G) (st : StableAt 10 G)
    (lim : (pts G).card ≤ 12) : Floors 10 (pts G).card G.card := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) lim
  have h := del 12 (.inl rfl) _ (g.uniform inside_pts sz) (ne.image _)
    (irreducible_move sz no g) (g.support.le.trans lim) 10 le_rfl (by decide)
    (fun _ => stable_move sz st g)
  rwa [g.support,g.row_count inside_pts] at h

theorem twice_order (b : Floors 10 m n) : 2*m ≤ n := by
  by_cases h : m ≤ 11
  · exact b.first (by decide) h
  have := b.upper
  have := b.full_a le_rfl (by omega)
  omega

end

section
/- The consequences of (res) in Section 2. -/

variable {V : Finset α}

theorem residual_descent (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : MaximalSize F M) : Descent (F \ M) := by
  have sz : Uniform 3 (F \ M) := fun _ h => a.sz _ (mem_sdiff.mp h).1
  have z : nup (F \ M) ≤ nup F := nup_mono sdiff_subset
  have hi : 2 * nup (F \ M) < tau 2 (F \ M) := by have := a.rem M m; omega
  have l : ∀ H ⊆ F \ M, nup H < nup (F \ M) → Paid 2 H :=
    fun H s r => low H (fun _ z => sz _ (s z)) (nup_bound.mpr (by omega))
  exact ⟨sz,forbid sz hi l,l⟩

theorem extend_one (a : Costly F) (low : UpToNine α) (p : nup F = 10) (t : T ∈ F) :
    ∃ M, MaximalSize F M ∧ T ∈ M := by
  have s := singleton_subset_iff.mpr t
  have u := one_price a.sz s (card_singleton _)
  obtain ⟨M,i,m⟩ := grow a.sz low a.price p s (by simp [Packed]) (by rw [card_singleton]; omega)
  exact ⟨M,m,i (mem_singleton_self _)⟩

theorem pair_touch (sz : Uniform 3 F) (d : x ≠ y) (t : T ∈ F) (w : V ∈ F)
    (a : x ∈ T) (b : y ∈ T) (c : x ∈ V) (e : y ∈ V) : Touch T V :=
  touching_face (C:={x,y}) ((sz _ t).trans (sz _ w).symm)
    (by rw [sz _ t]; simp [d]) (insert_subset a (singleton_subset_iff.mpr b)) (insert_subset c (singleton_subset_iff.mpr e))

theorem residual_support (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : MaximalSize F M) (x : α) : pts (Link x (F \ M)) = pts (Link x F) := by
  apply Subset.antisymm (pts_mono (link_sub sdiff_subset))
  intro y u
  obtain ⟨d,T,t,b,c⟩ := seen_link.mp u
  by_cases h : T ∈ M
  · obtain ⟨V,w,e,f,n⟩ := (a.descent low p).two_tips t b c
    have r : V ∉ M := fun z => n (m.2.1 V z T h (pair_touch a.sz d w t e f b c))
    exact seen_link.mpr ⟨d,V,mem_sdiff.mpr ⟨w,r⟩,e,f⟩
  exact seen_link.mpr ⟨d,T,mem_sdiff.mpr ⟨t,h⟩,b,c⟩

theorem survives_twice (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : MaximalSize F M) (d : x ≠ y) (t : T ∈ M) (b : x ∈ T) (c : y ∈ T) :
    ∃ V ∈ F \ M, ∃ E ∈ F \ M, E ≠ V ∧ x ∈ V ∧ y ∈ V ∧ x ∈ E ∧ y ∈ E := by
  have j : y ∈ pts (Link x F) := seen_link.mpr ⟨d,T,m.1 t,b,c⟩
  rw [←residual_support a low p m] at j
  obtain ⟨_,V,w,e,f⟩ := seen_link.mp j
  obtain ⟨E,k,i,l,n⟩ := (residual_descent a low p m).two_tips w e f
  exact ⟨V,w,E,k,n,e,f,i,l⟩

theorem completions (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (x : α) : Minimum (Link x F) 3 := by
  intro y h
  obtain ⟨d,T,t,b,c⟩ := seen_link.mp h
  obtain ⟨M,m,i⟩ := extend_one a low p t
  obtain ⟨V,w,E,k,n,e,f,j,l⟩ := survives_twice a low p m d i b c
  have tv : T ≠ V := fun r => (mem_sdiff.mp w).2 (r ▸ i)
  have te : T ≠ E := fun r => (mem_sdiff.mp k).2 (r ▸ i)
  let D : Family α := {T,V,E}
  have size : D.card = 3 := card_eq_three.mpr ⟨T,V,E,tv,te,n.symm,rfl⟩
  let B := Link y (Link x F)
  have lift (A : Finset α) (u : A ∈ F) (v : x ∈ A) (z : y ∈ A) :
      A ∈ B.image (fun R => insert x (insert y R)) := by
    have u' : A.erase x ∈ Link x F :=
      at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase v]⟩
    have z' : y ∈ A.erase x := mem_erase.mpr ⟨d.symm,z⟩
    exact mem_image.mpr ⟨(A.erase x).erase y,
      at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase z']⟩,
      by rw [insert_erase z',insert_erase v]⟩
  have sub : D ⊆ B.image (fun R => insert x (insert y R)) :=
    insert_subset (lift T t b c)
      (insert_subset (lift V (mem_sdiff.mp w).1 e f)
        (singleton_subset_iff.mpr (lift E (mem_sdiff.mp k).1 j l)))
  exact size.ge.trans ((card_le_card sub).trans card_image_le)

theorem triple_shadow_move (g : Good f (pts F)) :
    (shadow (ren f F)).card ≤ (shadow F).card := by
  have s : shadow (ren f F) ⊆ ren f (shadow F) := by
    intro X t
    obtain ⟨Y,y,i,v⟩ := mem_shadow.mp t
    obtain ⟨U,u,rfl⟩ := mem_image.mp y
    have h := take_image i
    have z := g.size ((show takeBack f U X ⊆ U from filter_subset _ _).trans (inside_pts _ u))
    exact mem_image.mpr ⟨takeBack f U X,mem_shadow.mpr ⟨U,u,filter_subset _ _,by rwa [← z,h]⟩,h⟩
  exact (card_le_card s).trans card_image_le

end

section
/- The two shadow bounds. The second proof uses a parity cut up to order
   21, avoiding the auxiliary matching argument in Section 6. -/

theorem order_and_count (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (del : DeletionCheck) (v : α) (i : v ∈ pts F) :
    5 ≤ (pts (Link v F)).card ∧
      ((pts (Link v F)).card ≤ 12 → 2*(pts (Link v F)).card ≤ (Link v F).card) ∧
      3 * (pts (Link v F)).card ≤ 2 * (Link v F).card := by
  have third : 3 * (pts (Link v F)).card ≤ 2 * (Link v F).card := by
    have e := sum_le_sum (completions a low p v)
    rwa [sum_const,smul_eq_mul,Nat.mul_comm,link_card_sum (at_link_size a.sz)] at e
  by_cases lim : (pts (Link v F)).card ≤ 12
  · have st := a.stable low v
    rw [p] at st
    have d := deletion_at_ten del (at_link_size a.sz) (point_link i) (a.irr.lower a.sz v) st lim
    exact ⟨d.five, fun _ => twice_order d, third⟩
  exact ⟨by omega, fun h => (lim h).elim, third⟩

theorem short_shadow (a : Costly F) (nine : NineCheck) (del : DeletionCheck)
    (cut : CutGraphCheck) (lim : (pts F).card ≤ 12) : 51 ≤ (shadow F).card := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) lim
  have b := a.move g
  have t := b.table (.inl rfl) (nine_transfer nine) del
  apply le_trans _ (triple_shadow_move g)
  apply (cut _ (uniform_shadow (ren f F)) (by rw [shadow_order b.sz]; exact b.order)
    (by rwa [shadow_order b.sz,g.support]) ?_ (fun Y => b.price.trans (shadow_cut b.sz Y))).1
  rw [shadow_order b.sz]
  intro v m
  rw [degree_eq]
  exact (t v m).five

open GreedyCut in
def parityCredit : ℕ → ℕ
  | 0 => 0
  | 1 | 3 | 5 => 60
  | 2 => 40
  | 4 => 48
  | 6 => 51
  | 7 => 59
  | 9 => 58
  | 11 => 57
  | 13 | 15 => 56
  | 17 | 19 => 55
  | 8 | 10 | 12 | 14 | 16 | 18 | 20 => 52
  | _ => 0

theorem parity_allowed : GreedyCut.Allowed parityCredit 120 := by
  intro d
  by_cases b : d < 21
  · have t : ∀ i : Fin 21, (i.val+1)*parityCredit i ≤ 120*(i.val%2) +
        i.val*parityCredit (i.val-1) := by decide +kernel
    exact t ⟨d,b⟩
  have z : parityCredit d = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 21 ≤ d by omega)
    rw [add_comm]; rfl
  rw [z,mul_zero]
  exact Nat.zero_le _

open GreedyCut in
theorem long_shadow (sz : Uniform 2 G) (lo : 13 ≤ (pts G).card)
    (cap : (pts G).card ≤ 21) (mind : Minimum G 5)
    (cuts : ∀ B, 21 ≤ (internalEdges G B).card) : 48 ≤ G.card := by
  obtain ⟨A,_,k⟩ := partition parity_allowed sz inside_pts
  have l : (∑ _x ∈ pts G, 51) ≤ potential parityCredit G (pts G) := by
    refine sum_le_sum ?_
    intro x h
    have upper := card_le_card (adj_sub inside_pts (F:=G) x)
    rw [card_erase_of_mem h] at upper
    have z := mind x h
    rw [←deg_link sz] at z
    have t : ∀ i : Fin 21, 5 ≤ (i : ℕ) → 51 ≤ parityCredit i := by decide +kernel
    exact t ⟨deg G x,by unfold deg;omega⟩ z
  rw [sum_const,smul_eq_mul] at l
  have := cuts A
  omega

end

section
/- A small irreducible graph lemma. At order six the inherited unconditional
   lower bound is eleven edges. Two missing pairs at one vertex are impossible. -/

variable {a b c r : α} {A B C D : Finset α}

theorem three_test (sz : Uniform 2 G) (no : NoLinkReduction 1 G)
    (xs : A ∈ G) (ys : B ∈ G) (zs : C ∈ G)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (size : D.card = 3) (cov : ∀ T ∈ G, T ≠ B → ¬Disjoint D T) : False := by
  have away (E R : Finset α) (m : E ∈ G) (d : Disjoint E R) : ¬Touch E R := by
    intro t
    obtain ⟨U,u,f,g⟩ := t.common (k := 1) (sz _ m)
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < U.card by omega)
    exact disjoint_left.mp d (f h) (g h)
  have diff (E R : Finset α) (m : E ∈ G) (d : Disjoint E R) : E ≠ R :=
    fun h => away E R m d (h ▸ self_touch E)
  let M : Family α := {A,B,C}
  have sub : M ⊆ G := insert_subset xs (insert_subset ys (singleton_subset_iff.mpr zs))
  have p : Packed M := by
    intro X i Y j h
    simp only [M,mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
    · rfl
    · exact (away _ _ xs ab h).elim
    · exact (away _ _ xs ac h).elim
    · exact (away _ _ xs ab h.symm).elim
    · rfl
    · exact (away _ _ ys bc h).elim
    · exact (away _ _ xs ac h.symm).elim
    · exact (away _ _ ys bc h.symm).elim
    rfl
  have price := no M sub p (insert_nonempty _ _)
  have cnt : M.card = 3 := card_eq_three.mpr
    ⟨_,_,_,diff _ _ xs ab,diff _ _ xs ac,diff _ _ ys bc,rfl⟩
  apply price.not_ge
  refine tau_le ⟨D.image (fun i => ({i} : Finset α)),?_,?_,card_image_le.trans (by omega)⟩
  · intro E i
    obtain ⟨_,_,rfl⟩ := mem_image.mp i
    exact card_singleton _
  intro E i
  obtain ⟨ee,n⟩ := mem_sdiff.mp i
  obtain ⟨w,u,g⟩ := not_disjoint_iff.mp
    (cov E (near_sub ee) (fun d => n (d ▸ show B ∈ M by simp [M])))
  exact ⟨_,mem_image_of_mem _ u,singleton_subset_iff.mpr g⟩

theorem pair_formula {i j k l : α} :
    ({i,j} : Finset α) = {k,l} ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  constructor
  · intro h
    have d := congrArg (fun S : Finset α => i ∈ S) h
    have e := congrArg (fun S : Finset α => j ∈ S) h
    have f := congrArg (fun S : Finset α => k ∈ S) h
    have g := congrArg (fun S : Finset α => l ∈ S) h
    simp only [mem_insert,mem_singleton] at d e f g
    grind
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact pair_comm _ _

theorem five_holes (m : M.card ≤ 4) (i : A ∈ M) (j : B ∈ M) (k : C ∈ M)
    (l : D ∈ M) (n : E ∈ M)
    (sep : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ A ≠ E ∧ B ≠ C ∧ B ≠ D ∧ B ≠ E ∧
      C ≠ D ∧ C ≠ E ∧ D ≠ E) : False := by
  obtain ⟨a,b,c,d,e,f,g,h,u,v⟩ := sep
  have s : ({A,B,C,D,E} : Family α) ⊆ M :=
    insert_subset i (insert_subset j (insert_subset k (insert_subset l (singleton_subset_iff.mpr n))))
  have q := (card_le_card s).trans m
  simp [a,b,c,d,e,f,g,h,u,v] at q

set_option maxHeartbeats 1500000 in
theorem one_miss (sz : Uniform 2 G) (no : NoLinkReduction 1 G)
    (n : (pts G).card = 6) (edges : 11 ≤ G.card)
    (i : x ∈ pts G) (j : y ∈ pts G) (k : z ∈ pts G)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (s : ({x,y} : Finset α) ∉ G) (t : ({x,z} : Finset α) ∉ G) : False := by
  let L : Finset α := {x,y,z}
  have l : L.card = 3 := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  have sub : L ⊆ pts G := insert_subset i (insert_subset j (singleton_subset_iff.mpr k))
  have r : (pts G \ L).card = 3 := by rw [card_sdiff_of_subset sub,l,n]
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp r
  have ma : a ∈ pts G ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z :=
    by have u : a ∈ pts G \ L := by simp [e]
       simpa only [mem_sdiff,L,mem_insert,mem_singleton,not_or] using u
  have mb : b ∈ pts G ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z :=
    by have u : b ∈ pts G \ L := by simp [e]
       simpa only [mem_sdiff,L,mem_insert,mem_singleton,not_or] using u
  have mc : c ∈ pts G ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z :=
    by have u : c ∈ pts G \ L := by simp [e]
       simpa only [mem_sdiff,L,mem_insert,mem_singleton,not_or] using u
  obtain ⟨ia,ax,ay,az⟩ := ma
  obtain ⟨ib,bx,b_y,bz⟩ := mb
  obtain ⟨ic,cx,cy,cz⟩ := mc
  have cost : ({a,b,c} : Finset α).card = 3 := by rw [←e]; exact r
  have cov (T : Finset α) (u : T ∈ G) (h : T ≠ {y,z}) : ¬Disjoint {a,b,c} T := by
    intro d
    rw [←e] at d
    have v : T ⊆ L := by
      intro w m
      by_contra v
      exact disjoint_left.mp d (mem_sdiff.mpr ⟨inside_pts _ u m,v⟩) m
    obtain ⟨p,q,diff,rfl⟩ := card_eq_two.mp (sz _ u)
    have g := v (mem_insert_self _ _)
    have w := v (mem_insert_of_mem (mem_singleton_self _))
    simp only [L,mem_insert,mem_singleton] at g w
    have d1 : ({p,q} : Finset α) ≠ {x,y} := fun v => s (v ▸ u)
    have d2 : ({p,q} : Finset α) ≠ {x,z} := fun v => t (v ▸ u)
    simp only [Ne,pair_formula] at h d1 d2
    grind only
  let J := (pts G).powersetCard 2 \ G
  have size : J.card ≤ 4 := by
    have sub' : G ⊆ (pts G).powersetCard 2 :=
      fun U v => mem_powersetCard.mpr ⟨inside_pts _ v,sz _ v⟩
    unfold J
    rw [card_sdiff_of_subset sub',card_powersetCard,n,
      show Nat.choose 6 2 = 15 by decide]
    omega
  have hole {p q : α} (g : p ∈ pts G) (h : q ∈ pts G) (w : p ≠ q)
      (u : ({p,q} : Finset α) ∉ G) : ({p,q} : Finset α) ∈ J :=
    mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset g (singleton_subset_iff.mpr h),by simp [w]⟩,u⟩
  have h1 := hole i j xy s
  have h2 := hole i k xz t
  have apart {p q r u : α} (d : p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u) :
      Disjoint ({p,q} : Finset α) {r,u} := by
    apply disjoint_left.mpr
    intro w i j
    simp only [mem_insert,mem_singleton] at i j
    grind only
  by_cases qr : ({y,z} : Finset α) ∈ G
  · have u : ({x,a} : Finset α) ∈ J ∨ ({b,c} : Finset α) ∈ J := by
      by_cases m : ({x,a} : Finset α) ∈ G
      · exact .inr (hole ib ic bc fun f => three_test sz no m qr f (apart (by grind only))
          (apart (by grind only)) (apart (by grind only)) cost cov)
      exact .inl (hole i ia ax.symm m)
    have v : ({x,b} : Finset α) ∈ J ∨ ({a,c} : Finset α) ∈ J := by
      by_cases m : ({x,b} : Finset α) ∈ G
      · exact .inr (hole ia ic ac fun f => three_test sz no m qr f (apart (by grind only))
          (apart (by grind only)) (apart (by grind only)) cost cov)
      exact .inl (hole i ib bx.symm m)
    have w : ({x,c} : Finset α) ∈ J ∨ ({a,b} : Finset α) ∈ J := by
      by_cases m : ({x,c} : Finset α) ∈ G
      · exact .inr (hole ia ib ab fun f => three_test sz no m qr f (apart (by grind only))
          (apart (by grind only)) (apart (by grind only)) cost cov)
      exact .inl (hole i ic cx.symm m)
    rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;>
      exact five_holes size h1 h2 u v w (by simp only [Ne,pair_formula]; grind only)
  have h3 := hole j k yz qr
  have co {B T : Finset α} (t : T ∈ G) (_ : T ≠ B) : ¬Disjoint {a,b,c} T :=
    cov T t fun d => qr (d ▸ t)
  have u : ({x,a} : Finset α) ∈ J ∨ ({y,b} : Finset α) ∈ J ∨ ({z,c} : Finset α) ∈ J := by
    by_cases m : ({x,a} : Finset α) ∈ G
    · by_cases l : ({y,b} : Finset α) ∈ G
      · exact .inr (.inr (hole k ic cz.symm fun f => three_test sz no m l f
          (apart (by grind only)) (apart (by grind only)) (apart (by grind only)) cost (fun _ => co)))
      exact .inr (.inl (hole j ib b_y.symm l))
    exact .inl (hole i ia ax.symm m)
  have v : ({x,b} : Finset α) ∈ J ∨ ({y,c} : Finset α) ∈ J ∨ ({z,a} : Finset α) ∈ J := by
    by_cases m : ({x,b} : Finset α) ∈ G
    · by_cases l : ({y,c} : Finset α) ∈ G
      · exact .inr (.inr (hole k ia az.symm fun f => three_test sz no m l f
          (apart (by grind only)) (apart (by grind only)) (apart (by grind only)) cost (fun _ => co)))
      exact .inr (.inl (hole j ic cy.symm l))
    exact .inl (hole i ib bx.symm m)
  rcases u with u|u|u <;> rcases v with v|v|v <;>
    exact five_holes size h1 h2 h3 u v (by simp only [Ne,pair_formula]; grind only)

end

section
/- Completeness before deleting a packing and the short-link rule afterwards. -/

theorem dense_six (del : DeletionCheck) (sz : Uniform 2 G) (ne : G.Nonempty)
    (no : NoLinkReduction 1 G) (lim : (pts G).card = 6) : 11 ≤ G.card := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) (show (pts G).card ≤ 12 by omega)
  have h := del 12 (.inl rfl) _ (g.uniform inside_pts sz) (ne.image _)
    (irreducible_move sz no g) (by rw [g.support,lim]; decide) 15 (by decide)
    le_rfl (fun e => (lt_irrefl _ e).elim)
  rw [g.support,g.row_count inside_pts,lim] at h
  exact h.middle le_rfl (by decide)

theorem complete_small (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (del : DeletionCheck) (i : v ∈ pts F) (b : (pts (Link v F)).card ≤ 6)
    (m : x ∈ pts (Link v F)) (l : y ∈ pts (Link v F)) (d : x ≠ y) :
    ({x,y} : Finset α) ∈ Link v F := by
  have sz : Uniform 2 (Link v F) := at_link_size a.sz
  obtain ⟨u,e,_⟩ := order_and_count a low p del v i
  by_cases f : (pts (Link v F)).card = 5
  · have eq : Link v F = (pts (Link v F)).powersetCard 2 := by
      apply eq_of_subset_of_card_le (fun T t => mem_powersetCard.mpr ⟨inside_pts _ t,sz _ t⟩)
      rw [card_powersetCard,f,show Nat.choose 5 2 = 10 by decide]
      have := e (by omega)
      omega
    exact eq.symm ▸ (show ({x,y} : Finset α) ∈ (pts (Link v F)).powersetCard 2 from
      mem_powersetCard.mpr ⟨insert_subset m (singleton_subset_iff.mpr l),by simp [d]⟩)
  have o : (pts (Link v F)).card = 6 := by omega
  by_contra miss
  obtain ⟨U,w,j⟩ := point_iff.mp m
  have ee : ∃ z, x ≠ z ∧ U = {x,z} := by
    obtain ⟨z,h⟩ := card_pos.mp (show 0 < (U.erase x).card by rw [card_erase_of_mem j,sz _ w];decide)
    obtain ⟨n,t⟩ := mem_erase.mp h
    exact ⟨z,n.symm,(eq_of_subset_of_card_le (insert_subset j (singleton_subset_iff.mpr t))
      (by rw [sz _ w]; simp [n.symm])).symm⟩
  obtain ⟨z,xz,rfl⟩ := ee
  have yz : y ≠ z := fun h => miss (h.symm ▸ w)
  obtain ⟨i',t⟩ := at_link.mp w
  obtain ⟨M,mm,tm⟩ := extend_one a low p t
  have nr := (residual_descent a low p mm).nr.lower
    (show Uniform 3 (F \ M) from fun _ z => a.sz _ (mem_sdiff.mp z).1) v
  have h := residual_support a low p mm v
  have cnt' : (pts (Link v (F \ M))).card = 6 := by rw [h,o]
  have ix : x ∈ pts (Link v (F \ M)) := by rwa [h]
  have iy : y ∈ pts (Link v (F \ M)) := by rwa [h]
  have iz : z ∈ pts (Link v (F \ M)) := by
    rw [h]
    exact inside_pts _ w (mem_insert_of_mem (mem_singleton_self _))
  have ne : (Link v (F \ M)).Nonempty := by
    obtain ⟨T,t,_⟩ := point_iff.mp ix
    exact ⟨_,t⟩
  have sr : Uniform 2 (Link v (F \ M)) := fun _ h => sz _ (link_sub sdiff_subset h)
  apply one_miss sr nr cnt' (dense_six del sr ne nr cnt') ix iy iz d xz yz
    (fun q => miss (link_sub sdiff_subset q))
  exact fun q => (mem_sdiff.mp (at_link.mp q).2).2 tm

theorem degree_small (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (del : DeletionCheck) (i : v ∈ pts F) (b : (pts (Link v F)).card ≤ 6) :
    Minimum (Link v F) 4 := by
  intro x m
  have sz : Uniform 2 (Link v F) := at_link_size a.sz
  have inc : (pts (Link v F)).erase x ⊆ GreedyCut.adj (Link v F) x := by
    intro y h
    obtain ⟨ne,j⟩ := mem_erase.mp h
    exact (GreedyCut.mem_adj sz).mpr ⟨ne.symm,complete_small a low p del i b m j ne.symm⟩
  have c := card_le_card inc
  rw [card_erase_of_mem m] at c
  rw [←GreedyCut.deg_link sz]
  unfold GreedyCut.deg
  have := (order_and_count a low p del v i).1
  omega

theorem residual_small (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (del : DeletionCheck) (mm : MaximalSize F M) (i : v ∈ pts F)
    (b : (pts (Link v F)).card ≤ 6) (m : x ∈ pts (Link v F))
    (l : y ∈ pts (Link v F)) (r : z ∈ pts (Link v F))
    (d : x ≠ y) (e : x ≠ z) (n : y ≠ z) :
    ({x,y} : Finset α) ∈ Link v (F \ M) ∨ ({x,z} : Finset α) ∈ Link v (F \ M) := by
  have s := complete_small a low p del i b m l d
  have t := complete_small a low p del i b m r e
  rw [link_diff]
  by_cases j : ({x,y} : Finset α) ∈ Link v M
  · refine .inr (mem_sdiff.mpr ⟨t,?_⟩)
    intro k
    have sz : Uniform 2 (Link v F) := at_link_size a.sz
    have c := link_packed mm.2.1 _ j _ k (touching_face (C:={x})
      (by rw [sz _ s,sz _ t]) (by rw [sz _ s,card_singleton])
      (singleton_subset_iff.mpr (mem_insert_self _ _))
      (singleton_subset_iff.mpr (mem_insert_self _ _)))
    exact (pair_formula.mp c).elim (fun h => n h.2) (fun h => e h.1)
  exact .inl (mem_sdiff.mpr ⟨s,j⟩)

end

section
/- These are the numerical and graph restrictions used on a surviving
   instance. The residual graph uses the same support as the full link. -/

structure LinkScreen (G D : Family α) : Prop where
  full : NoLinkReduction 1 G
  stable : StableAt 10 G
  residual : NoLinkReduction 1 D
  support : pts D = pts G
  five : 5 ≤ (pts G).card
  three : Minimum G 3
  ten : 10 ≤ G.card
  edges : (pts G).card ≤ 12 → 2*(pts G).card ≤ G.card
  large : 3*(pts G).card ≤ 2*G.card
  k1 : K1Bounds G
  clique : (pts G).card ≤ 6 → ∀ x ∈ pts G, ∀ y ∈ pts G, x ≠ y → ({x,y} : Finset α) ∈ G
  almost : (pts G).card ≤ 6 → ∀ x ∈ pts G, ∀ y ∈ pts G, ∀ z ∈ pts G,
    x ≠ y → x ≠ z → y ≠ z → ({x,y} : Finset α) ∈ D ∨ ({x,z} : Finset α) ∈ D
  short : (pts G).card ≤ 6 ∨ G.card < 14 → Minimum G 4
  degree : (pts G).card ≤ 10 → G.card < 2*(pts G).card + 2 → Minimum G 4
  degreeExtra : 7 ≤ (pts G).card → (pts G).card ≤ 10 →
    G.card < 2*(pts G).card + 3 → Minimum G 4

theorem k1_move (k1 : K1Table) {B : Family (Fin 21)} (sz : Uniform 2 B)
    (ne : B.Nonempty) (no : NoLinkReduction 1 B) (st : StableAt 10 B)
    (d : Minimum B 3) : K1Bounds B := by
  by_cases q : 7 ≤ (pts B).card ∧ (pts B).card ≤ 11
  · exact k1 B sz ne no st q.1 q.2 d
  constructor <;> intro i <;> omega

theorem degree_floor (d : Minimum G 3) (q : 7 ≤ (pts G).card)
    (l : (pts G).card ≤ 10) (k1 : K1Bounds G)
    (b : G.card < 2*(pts G).card + 3) : Minimum G 4 := by
  intro x m
  have g := d x m
  by_contra! h
  have e : ∃ v ∈ pts G, (Link v G).card = 3 := ⟨x,m,by omega⟩
  have v := k1.seven
  have w := k1.eight
  have i : (pts G).card = 9 → 21 ≤ G.card := fun p => k1.nineThree p e
  have j : (pts G).card = 10 → 23 ≤ G.card := fun p => k1.tenThree p e
  omega

variable {B J : Family (Fin 21)}

theorem screen_link (a : Costly B) (low : UpToNine (Fin 21)) (p : nup B = 10)
    (del : DeletionCheck) (k1 : K1Table) (m : MaximalSize B J)
    (v : Fin 21) (i : v ∈ pts B) : LinkScreen (Link v B) (Link v (B \ J)) := by
  obtain ⟨f,e,l⟩ := order_and_count a low p del v i
  have d := completions a low p v
  have g := a.irr.lower a.sz v
  have st := a.stable low v
  rw [p] at st
  have k := k1_move k1 (at_link_size a.sz) (point_link i) g st d
  have r := residual_descent a low p m
  refine ⟨g,st,r.nr.lower r.sz v,residual_support a low p m v,f,d,?_,e,l,k,?_,?_,?_,?_,?_⟩
  · by_cases s : (pts (Link v B)).card ≤ 12
    · have := e s
      omega
    omega
  · exact fun b _ j _ u t => complete_small a low p del i b j u t
  · exact fun b _ j _ u _ w t x y => residual_small a low p del m i b j u w t x y
  · intro h
    apply degree_small a low p del i
    by_cases q : (pts (Link v B)).card ≤ 12
    · have := e q
      omega
    omega
  · intro q s
    by_cases b : (pts (Link v B)).card ≤ 6
    · exact degree_small a low p del i b
    exact degree_floor d (by omega) q k (by omega)
  exact fun q b => degree_floor d q b k

/-- All shadow bounds, including the integer form of the balanced-cut test. -/
structure ShadowScreen (B : Family α) : Prop where
  cuts : ∀ X, 21 ≤ (internalEdges (shadow B) X).card
  small : (pts B).card ≤ 12 → 51 ≤ (shadow B).card
  large : 48 ≤ (shadow B).card
  balanced : 21*((pts B).card - (if (pts B).card % 2 = 0 then 1 else 0)) ≤
    (shadow B).card * (((pts B).card-1)/2)
  sum : 3*(shadow B).card ≤ 3*B.card
  short : (pts B).card ≤ 13 → 4*(shadow B).card ≤ 3*B.card

theorem screen_shadow (a : Costly F) (nine : NineCheck) (p : nup F = 10)
    (del : DeletionCheck) (cut : CutGraphCheck) : ShadowScreen F := by
  have low : UpToNine α := nine_transfer nine
  have q := a.order
  have w := (a.descent low p).support_bound
  have h := fun v i => order_and_count a low p del v i
  have cuts := fun Y => a.price.trans (shadow_cut a.sz Y)
  have sm := short_shadow a nine del cut
  have big : 48 ≤ (shadow F).card := by
    by_cases b : (pts F).card ≤ 12
    · exact le_trans (by decide : 48 ≤ 51) (sm b)
    refine long_shadow (uniform_shadow F) ?_ ?_ ?_ cuts
    · rw [shadow_order a.sz]
      omega
    · rw [shadow_order a.sz]
      omega
    unfold Minimum
    rw [shadow_order a.sz]
    intro x s
    rw [degree_eq]
    exact (h x s).1
  refine ⟨cuts,sm,big,?_,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ big)
    split <;> omega
  · have u := sum_le_sum (s:=pts F) (fun v i => (h v i).2.2)
    rw [←mul_sum,←mul_sum,sum_degrees a.sz,link_card_sum a.sz] at u
    omega
  intro b
  have z := sum_le_sum (s:=pts F)
    (fun v i => (h v i).2.1 (by have := card_lt_card (link_strict i); omega))
  rw [←mul_sum,sum_degrees a.sz,link_card_sum a.sz] at z
  omega

end

section
/- The exchange inequality in Section 4. We minimize energy plus support
   among all maximum packings and, subject to that, minimize energy. -/

variable {V : Finset α} {W : Family α}

def uses (M : Family α) (x : α) := (M.filter (fun T => x ∈ T)).card

def energy (F M : Family α) := ∑ x ∈ pts F, (uses M x).choose 2

def score (F M : Family α) := energy F M + (pts M).card

structure Optimal (F M : Family α) : Prop where
  maximum : MaximalSize F M
  first : ∀ W, MaximalSize F W → score F M ≤ score F W
  second : ∀ W, MaximalSize F W → score F W = score F M → energy F M ≤ energy F W

theorem optimal_exists (F : Family α) : ∃ M, Optimal F M := by
  classical
  let S := F.powerset.filter (MaximalSize F)
  obtain ⟨M,m⟩ := pack_exists F
  have t : S.Nonempty := ⟨M,mem_filter.mpr ⟨mem_powerset.mpr m.1,m⟩⟩
  obtain ⟨N,n,w⟩ := exists_min_image S (score F) t
  let L := S.filter (fun T => score F T = score F N)
  have non : L.Nonempty := ⟨N,mem_filter.mpr ⟨n,rfl⟩⟩
  obtain ⟨W,l,e⟩ := exists_min_image L (energy F) non
  obtain ⟨i,q⟩ := mem_filter.mp l
  have hit {T} (h : MaximalSize F T) : T ∈ S := mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  exact ⟨W,(mem_filter.mp i).2,fun T h => q.le.trans (w T (hit h)),
    fun T h z => e T (mem_filter.mpr ⟨hit h,z.trans q⟩)⟩

theorem begin_exchange (m : MaximalSize F M) (sz : Uniform 3 F)
    (out : x ∉ pts M) (t : T ∈ F) (xt : x ∈ T) :
    ∃ V y, Shift F M V T x y := by
  obtain ⟨V,u,w⟩ := m.hit t
  have xv : x ∉ V := fun j => out (inside_pts _ u j)
  obtain ⟨y,yv,yt⟩ := vanish (by rw [sz _ (m.1 u),sz _ t])
    (show V ≠ T from fun e => xv (e.symm ▸ xt))
  exact ⟨V,y,out,u,t,w,yv,yt,xt,xv⟩

theorem exchange (m : MaximalSize F M) (sz : Uniform 3 F) (s : Shift F M V T x y) :
    MaximalSize F (replace M V T) := by
  have notin : T ∉ M.erase V :=
    fun h => s.out (inside_pts _ (mem_of_mem_erase h) s.move.intoP)
  have old : Packed (M.erase V) :=
    fun _ i _ j => m.2.1 _ (mem_of_mem_erase i) _ (mem_of_mem_erase j)
  refine ⟨insert_subset s.mem ((erase_subset _ _).trans m.1),old.add ?_,?_⟩
  · intro P i t
    obtain ⟨ne,j⟩ := mem_erase.mp i
    have xp : x ∉ P := fun e => s.out (inside_pts _ j e)
    exact ne (m.2.1 P j V s.row (touching_face (C:=T.erase x)
      (by rw [sz _ (m.1 j),sz _ (m.1 s.row)])
      (by rw [card_erase_of_mem s.move.intoP,sz _ s.mem,sz _ (m.1 j)])
      (t.symm.side s.move.intoP xp) (s.move.hit.symm.side s.move.intoP s.move.notU)))
  intro N n pn
  have := m.2.2 _ n pn
  rw [replace,card_insert_of_notMem notin,card_erase_of_mem s.row]
  omega

theorem use_insert (h : T ∉ M) (x : α) :
    uses (insert T M) x = uses M x + if x ∈ T then 1 else 0 := by
  unfold uses
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun i => h (mem_filter.mp i).1)]
  simp

theorem unused (h : x ∉ pts M) : uses M x = 0 := by
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    fun _ i => h (inside_pts _ (mem_filter.mp i).1 (mem_filter.mp i).2))

theorem exchange_cost (m : MaximalSize F M) (s : Shift F M V T x y) :
    energy F M = energy F (replace M V T) + uses (M.erase V) y := by
  have e : y ∈ pts F := inside_pts _ (m.1 s.row) s.move.fromU
  have notin : T ∉ M.erase V :=
    fun h => s.out (inside_pts _ (mem_of_mem_erase h) s.move.intoP)
  have h (z : α) : uses M z = uses (M.erase V) z + if z ∈ V then 1 else 0 := by
    simpa only [insert_erase s.row] using use_insert (notMem_erase V M) z
  have step (z : α) (_ : z ∈ pts F) : (uses M z).choose 2 =
      (uses (replace M V T) z).choose 2 + if z = y then uses (M.erase V) y else 0 := by
    rw [h,replace,use_insert notin]
    by_cases u : z = y
    · subst z
      simp only [s.move.fromU,s.move.notP,if_true,if_false,add_zero]
      rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
    by_cases v : z = x
    · subst z
      have g : x ∉ pts (M.erase V) := fun j => s.out (pts_mono (erase_subset _ _) j)
      simp [s.move.intoP,s.move.notU,u,unused g]
    have w : z ∈ T ↔ z ∈ V := by simp [s.move.mem,v,u]
    simp only [w,u,if_false,add_zero]
  rw [energy,energy,sum_congr rfl step,sum_add_distrib,sum_ite_eq',if_pos e]

theorem exchange_step (m : Optimal F M) (sz : Uniform 3 F) (s : Shift F M V T x y) :
    Optimal F (replace M V T) ∧ y ∉ pts (replace M V T) := by
  let L := replace M V T
  have lm : MaximalSize F L := exchange m.maximum sz s
  have sup : pts L ⊆ insert x (pts M) := by
    intro w i
    obtain ⟨P,j,k⟩ := point_iff.mp i
    rcases mem_insert.mp j with rfl|a
    · rcases s.move.mem.mp k with rfl|a
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (inside_pts _ s.row a.1)
    exact mem_insert_of_mem (inside_pts _ (mem_of_mem_erase a) k)
  have cap := card_le_card sup
  rw [card_insert_of_notMem s.out] at cap
  have cost : energy F M = energy F L + uses (M.erase V) y := exchange_cost m.maximum s
  have gone (e : uses (M.erase V) y = 0) : y ∉ pts L := by
    intro i
    obtain ⟨P,j,k⟩ := point_iff.mp i
    rcases mem_insert.mp j with rfl|a
    · exact s.move.notP k
    exact notMem_empty P ((card_eq_zero.mp e) ▸ mem_filter.mpr ⟨a,k⟩)
  have eq : score F L = score F M := by
    apply le_antisymm _ (m.first L lm)
    unfold score
    by_cases g : uses (M.erase V) y = 0
    · have h : insert y (pts L) ⊆ insert x (pts M) :=
        insert_subset (mem_insert_of_mem (inside_pts _ s.row s.move.fromU)) sup
      have z := card_le_card h
      rw [card_insert_of_notMem (gone g),card_insert_of_notMem s.out] at z
      omega
    omega
  have r := m.second L lm eq
  have same : energy F M = energy F L := by omega
  exact ⟨⟨lm,fun W w => eq.le.trans (m.first W w),
    fun W w z => same.ge.trans (m.second W w (z.trans eq))⟩,gone (by omega)⟩

end

section
/- The alternating paths use the original Reach, loose and trails.
   The new invariant is the set of pairs that remain after removing
   every vertex that can be absent in a reachable packing. -/

variable {V : Finset α} {W : Family α}

theorem reachable_optimal (r : Reach F M W) (m : Optimal F M) (sz : Uniform 3 F) :
    Optimal F W := by
  induction r with
  | start => exact m
  | next _ s ih => exact (exchange_step ih sz s).1

theorem stays_simple (_s : Shift F M V T x y) (gone : y ∉ pts (replace M V T)) :
    ¬ multiple M y := by
  have one : ∀ L ∈ M, y ∈ L → L = V := by
    intro L i j
    by_contra n
    exact gone (point_iff.mpr ⟨_,mem_insert_of_mem (mem_erase.mpr ⟨n,i⟩),j⟩)
  rintro ⟨P,p,Q,q,n,h,g⟩
  exact n ((one _ p h).trans (one _ q g).symm)

theorem reachable_multiple (r : Reach F M W) (m : Optimal F M) (sz : Uniform 3 F)
    (z : α) : multiple W z ↔ multiple M z := by
  induction r with
  | start => rfl
  | @next L V T x y k s ih =>
    have opt := reachable_optimal k m sz
    have gone := (exchange_step opt sz s).2
    have h : T ∉ L.erase V :=
      fun w => s.out (inside_pts _ (mem_of_mem_erase w) s.move.intoP)
    have rev : Shift F (replace L V T) T V y x :=
      ⟨gone,mem_insert_self _ _,opt.maximum.1 s.row,s.move.rev⟩
    have eq : replace (replace L V T) T V = L := by
      rw [replace,replace,erase_insert h,insert_erase s.row]
    refine Iff.trans ?_ ih
    constructor
    · intro a
      have u := exchange_multi gone rev.move (stays_simple rev (by rw [eq]; exact s.out)) a
      rwa [eq] at u
    exact exchange_multi s.out s.move (stays_simple s gone)

theorem outside_repeated (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : MaximalSize F M) (out : x ∉ pts M)
    (t : T ∈ F) (xt : x ∈ T) (zy : z ∈ T.erase x) : multiple M z := by
  obtain ⟨n,j⟩ := mem_erase.mp zy
  obtain ⟨V,y,s⟩ := begin_exchange m a.sz out t xt
  have vz := s.move.hit.symm.side xt s.move.notU zy
  by_contra simple
  have inclusion : Link z (Link x F) ⊆ (V.erase z).powersetCard 1 := by
    intro R u
    obtain ⟨nz,b⟩ := at_link.mp u
    obtain ⟨nx,h⟩ := at_link.mp b
    obtain ⟨U,w,e⟩ := begin_exchange m a.sz out h (mem_insert_self _ _)
    have inc : insert z R ⊆ U := by
      simpa only [erase_insert nx] using e.move.hit.symm.side e.move.intoP e.move.notU
    have eq : U = V := by
      by_contra d
      exact simple ⟨U,e.row,V,s.row,d,inc (mem_insert_self _ _),vz⟩
    subst U
    exact mem_powersetCard.mpr ⟨fun i q => mem_erase.mpr
      ⟨fun h => nz (h ▸ q),inc (mem_insert_of_mem q)⟩,at_link_size (at_link_size a.sz) _ u⟩
  have o := completions a low p x z (seen_link.mpr ⟨n.symm,T,t,xt,j⟩)
  have f := card_le_card inclusion
  rw [card_powersetCard,card_erase_of_mem vz,a.sz _ (m.1 s.row),Nat.choose_one_right] at f
  omega

theorem kept_pair (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : Optimal F M) (t : T ∈ F) (xt : x ∈ T) (l : loose F M x) :
    stayed F M T = T.erase x := by
  ext z
  constructor
  · intro j
    obtain ⟨zt,n⟩ := has_stayed.mp j
    exact mem_erase.mpr ⟨fun e => n (e.symm ▸ l),zt⟩
  intro j
  refine has_stayed.mpr ⟨(mem_erase.mp j).2,?_⟩
  obtain ⟨W,r,out⟩ := l
  have w := (reachable_optimal r m a.sz).maximum
  have rep := (reachable_multiple r m a.sz z).mp (outside_repeated a low p w out t xt j)
  rintro ⟨L,h,g⟩
  obtain ⟨V,v,_,_,_,u,_⟩ := (reachable_multiple h m a.sz z).mpr rep
  exact g (inside_pts _ v u)

theorem reachable_image (r : Reach F M W) (m : Optimal F M) (sz : Uniform 3 F) :
    W.image (stayed F M) ⊆ M.image (stayed F M) := by
  induction r with
  | start => exact Subset.refl _
  | @next L V T x y k s ih =>
    have opt := reachable_optimal k m sz
    have lx : loose F M x := ⟨_,k,s.out⟩
    have ly : loose F M y := ⟨_,k.next s,(exchange_step opt sz s).2⟩
    have e : stayed F M T = stayed F M V := by
      ext z
      rw [has_stayed,has_stayed,s.move.mem]
      constructor
      · rintro ⟨h,n⟩
        exact ⟨(h.resolve_left (fun g => n (g.symm ▸ lx))).1,n⟩
      rintro ⟨h,n⟩
      exact ⟨.inr ⟨h,fun g => n (g.symm ▸ ly)⟩,n⟩
    intro X i
    obtain ⟨P,o,rfl⟩ := mem_image.mp i
    apply ih
    rcases mem_insert.mp o with rfl|u
    · rw [e]
      exact mem_image_of_mem _ s.row
    exact mem_image_of_mem _ (mem_of_mem_erase u)

theorem original_pair (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : Optimal F M) (t : T ∈ F) (xt : x ∈ T) (l : loose F M x) :
    T.erase x ∈ (trails F M).image (stayed F M) := by
  have e := kept_pair a low p m t xt l
  obtain ⟨W,r,out⟩ := l
  have w := (reachable_optimal r m a.sz).maximum
  obtain ⟨V,y,s⟩ := begin_exchange w a.sz out t xt
  have j := reachable_image (r.next s) m a.sz (mem_image_of_mem _ (mem_insert_self _ _))
  obtain ⟨P,i,h⟩ := mem_image.mp j
  refine mem_image.mpr ⟨P,on_trail.mpr ⟨i,?_⟩,h.trans e⟩
  by_contra! deny
  have eq : stayed F M P = P := by
    ext z
    exact has_stayed.trans ⟨And.left,fun x => ⟨x,deny _ x⟩⟩
  rw [eq,e] at h
  have count := congrArg card h
  rw [a.sz _ (m.maximum.1 i),card_erase_of_mem xt,a.sz _ t] at count
  contradiction

theorem optimal_spans (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (m : Optimal F M) : pts F = pts M := by
  apply Subset.antisymm _ (pts_mono m.maximum.1)
  intro x w
  by_contra out
  obtain ⟨T,t,xt⟩ := point_iff.mp w
  have lx : loose F M x := ⟨_,Reach.start,out⟩
  obtain ⟨_,r,_⟩ := mem_image.mp (original_pair a low p m t xt lx)
  have sub : trails F M ⊆ M := fun _ j => (on_trail.mp j).1
  apply (a.descent low p).neighbourhood (sub.trans m.maximum.1)
    (fun _ i _ j => m.maximum.2.1 _ (sub i) _ (sub j)) ⟨_,r⟩
    (C:=(trails F M).image (stayed F M))
  · intro E i
    obtain ⟨U,u,rfl⟩ := mem_image.mp i
    obtain ⟨j,y,k,l⟩ := on_trail.mp u
    rw [kept_pair a low p m (m.maximum.1 j) k l,card_erase_of_mem k,a.sz _ (m.maximum.1 j)]
  · exact card_image_le.trans (by omega)
  intro P q U u j
  obtain ⟨i,y,yu,l⟩ := on_trail.mp u
  by_cases yp : y ∈ P
  · exact ⟨_,original_pair a low p m q yp l,erase_subset y P⟩
  exact ⟨_,mem_image_of_mem (stayed F M) u,
    by rw [kept_pair a low p m (m.maximum.1 i) yu l];exact j.side yu yp⟩

end

section
/- The canonical tie-break can use one fixed order per support size. Its
   actual computation and the identification of representatives are external. -/

def ConnectedByPoints (M : Family α) :=
  ∀ R ⊂ M, R.Nonempty → ∃ V ∈ M \ R, ∃ x ∈ V, x ∈ pts R

abbrev Code (α : Type*) := Family α → Fin 2950247

structure Chosen (F M : Family α) (rank : Code α) : Prop where
  maximum : MaximalSize F M
  spans : pts F = pts M
  loss : ∀ L, MaximalSize F L →
    energy F M + ((pts F).card - (pts L).card) ≤ energy F L
  first : ∀ L, MaximalSize F L → pts L = pts F →
    energy F L = energy F M → rank M ≤ rank L

theorem choose_packing (a : Costly F) (low : UpToNine α) (p : nup F = 10)
    (rank : Code α) : ∃ M, Chosen F M rank := by
  classical
  let S := F.powerset.filter (Optimal F)
  obtain ⟨N,u⟩ := optimal_exists F
  have t : S.Nonempty := ⟨N,mem_filter.mpr ⟨mem_powerset.mpr u.maximum.1,u⟩⟩
  obtain ⟨M,i,w⟩ := exists_min_image S rank t
  have m := (mem_filter.mp i).2
  have e := optimal_spans a low p m
  refine ⟨M,m.maximum,e,?_,?_⟩
  · intro L l
    have r := m.first L l
    unfold score at r
    have j := card_le_card (pts_mono l.1)
    rw [←e] at r
    omega
  intro L l y h
  have z : score F L = score F M := by rw [score,score,h,y,e]
  exact w L (mem_filter.mpr ⟨mem_powerset.mpr l.1,l,
    fun W a => z.le.trans (m.first W a),
    fun W a s => h.le.trans (m.second W a (s.trans z))⟩)

/-- The selected rows touched by the proposed new rows are `near M N`. -/
def switched (M N : Family α) := (M \ near M N) ∪ N

def PassesExchange (F M N : Family α) (rank : Code α) :=
  N.card ≤ (near M N).card ∧
  (N.card = (near M N).card →
    let L := switched M N
    ConnectedByPoints L ∧
    energy F M + ((pts F).card - (pts L).card) ≤ energy F L ∧
    (pts L = pts F → energy F L = energy F M → rank M ≤ rank L))

theorem exchange_test (d : Descent F) {rank : Code α} (m : Chosen F M rank)
    (s : N ⊆ F \ M) (pk : Packed N) : PassesExchange F M N rank := by
  have u := m.maximum
  have sep : Apart (M \ near M N) N := fun U i T t h =>
    (mem_sdiff.mp i).2 (near_iff.mpr ⟨(mem_sdiff.mp i).1,T,t,h.symm⟩)
  have old : Packed (M \ near M N) :=
    fun _ i _ j => u.2.1 _ (mem_sdiff.mp i).1 _ (mem_sdiff.mp j).1
  have sub : switched M N ⊆ F :=
    union_subset (sdiff_subset.trans u.1) (s.trans sdiff_subset)
  have packed : Packed (switched M N) := sep.combine old pk
  have count : (switched M N).card = M.card - (near M N).card + N.card := by
    rw [switched,card_union_of_disjoint sep.disjoint,card_sdiff_of_subset near_sub]
  have z := u.2.2 _ sub packed
  have b := card_le_card (near_sub (F:=M) (M:=N))
  refine ⟨by omega,?_⟩
  intro q
  have mm : MaximalSize F (switched M N) :=
    ⟨sub,packed,fun L i j => (u.2.2 L i j).trans (by omega)⟩
  exact ⟨fun _ h n => d.bridge mm h n,m.loss _ mm,m.first _ mm⟩

/-- An instance surviving the mathematical screens of Sections 2–6.
    In particular the cost condition is only for the chosen packing. -/
structure Screened (B J : Family (Fin 21)) (rank : Code (Fin 21)) : Prop where
  triples : Uniform 3 B
  order : 11 ≤ (pts B).card
  upper : (pts B).card ≤ 21
  number : nup B = 10
  tenRows : J.card = 10
  selected : Chosen B J rank
  connected : ∀ P, MaximalSize B P → ConnectedByPoints P
  candidates : ∀ T ∈ B, ∃ U ∈ J, Touch U T
  exchanges : ∀ N ⊆ B \ J, Packed N → PassesExchange B J N rank
  links : ∀ v ∈ pts B, LinkScreen (Link v B) (Link v (B \ J))
  graph : ShadowScreen B
  uncovered : 21 ≤ tau 2 (B \ J)

/-- The challenge left to the catalogue, search and SAT steps together.
    One choice of rank must work for all labelled instances. -/
def FinalSearch : Prop :=
  ∃ rank : Code (Fin 21), ∀ B J : Family (Fin 21), Screened B J rank → False

/-- The five inputs used by the deletion theorem alone. -/
structure DeletionInputs : Prop where
  nine : NineCheck
  del : DeletionCheck
  cut : CutGraphCheck
  k1 : K1Table
  search : FinalSearch

/-- The eight inputs used by the full twenty-one result. -/
structure Exhibited : Prop extends DeletionInputs where
  graph : LinkGraphCheck
  extra : GraphEightNine
  shadow12 : ShadowTwelve

theorem survived (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) {B : Family (Fin 21)} (a : Costly B) (p : nup B = 10)
    (rank : Code (Fin 21)) : ∃ J, Screened B J rank := by
  have low : UpToNine (Fin 21) := nine_transfer nine
  have d := a.descent low p
  obtain ⟨J,c⟩ := choose_packing a low p rank
  have m := c.maximum
  exact ⟨J,a.sz,a.order,by have := d.support_bound; omega,p,(max_nup m).symm.trans p,c,
    fun _ i _ h n => d.bridge i h n,fun _ t => m.hit t,
    fun _ s k => exchange_test d c s k,screen_link a low p del k1 m,
    screen_shadow a nine p del cut,by have := a.rem J m; omega⟩

theorem ten_from_search (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
    (k1 : K1Table) (search : FinalSearch) : TenDeletionCheck := by
  intro B sz p no _
  by_contra! h
  have a : Costly B := ⟨⟨sz,p.ge,fun P m => by have := h P m; omega⟩,no⟩
  obtain ⟨rank,r⟩ := search
  obtain ⟨J,j⟩ := survived nine del cut k1 a p rank
  exact r B J j

theorem DeletionInputs.ten (i : DeletionInputs) : TenDeletionCheck :=
  ten_from_search i.nine i.del i.cut i.k1 i.search

theorem Exhibited.legacy (i : Exhibited) : Inputs21 :=
  ⟨⟨i.nine,i.graph,i.cut,i.del⟩,i.toDeletionInputs.ten,i.extra,i.shadow12⟩

end

section
/- Sufficient witness conditions for the two graph checks. A zero first
   matching means a direct reduction. A nonempty one must be maximal and
   affordable. These conditions do not assume irreducibility or stability. -/

def VertexHits (D : Finset α) (T : Finset α) := ∃ x ∈ T, x ∈ D

def GraphWitness (k : ℕ) (G : Family α) :=
  ∃ J ⊆ G, Packed J ∧ ∃ C : Finset α, C.card ≤ J.card + 2 ∧
    (J.Nonempty → k ≤ J.card + 1 ∧
      ∀ T ∈ G \ J, VertexHits (pts J) T ∧ VertexHits C T) ∧
    ∃ K ⊆ G \ J, Packed K ∧ K.Nonempty ∧ (J.Nonempty → k ≤ K.card) ∧
      ∃ D : Finset α, D.card ≤ K.card ∧
        ∀ T ∈ (G \ J) \ K, VertexHits (pts K) T → VertexHits D T

theorem vertex_price (v : ∀ T ∈ G, VertexHits S T) : tau 1 G ≤ S.card := by
  refine tau_le ⟨S.image (fun i => ({i} : Finset α)),?_,?_,card_image_le⟩
  · intro E i
    obtain ⟨_,_,rfl⟩ := mem_image.mp i
    exact card_singleton _
  intro E i
  obtain ⟨x,j,k⟩ := v E i
  exact ⟨_,mem_image_of_mem _ k,singleton_subset_iff.mpr j⟩

theorem witness_reduction (sz : Uniform 2 G) (s : M ⊆ G) (d : S.card ≤ M.card)
    (v : ∀ T ∈ G \ M, VertexHits (pts M) T → VertexHits S T) :
    tau 1 (near G M \ M) ≤ M.card := by
  apply le_trans _ d
  apply vertex_price
  intro T i
  obtain ⟨j,o⟩ := mem_sdiff.mp i
  obtain ⟨t,W,w,e⟩ := near_iff.mp j
  obtain ⟨D,a,b,c⟩ := e.common (k := 1) (sz _ (s w))
  obtain ⟨x,g⟩ := card_pos.mp (show 0 < D.card by omega)
  exact v T (mem_sdiff.mpr ⟨t,o⟩) ⟨x,c g,inside_pts _ w (b g)⟩

theorem witness_forbidden (sz : Uniform 2 G) (no : NoLinkReduction 1 G)
    (st : StableAt (m+9) G) (w : GraphWitness m G) : False := by
  obtain ⟨J,s,j,C,c,a,K,t,k,b,u,D,d,v⟩ := w
  have p := witness_reduction (fun _ z => sz _ (mem_sdiff.mp z).1) t d v
  rcases J.eq_empty_or_nonempty with h|r
  · subst J
    simp only [sdiff_empty] at t p
    have := no K t k b
    omega
  obtain ⟨q,h⟩ := a r
  have pay := vertex_price (fun T i => (h T i).2)
  obtain ⟨L,l,y,z,f⟩ := st J s j (.inl (pay.trans c)) (by omega)
  have e : L = J := by
    refine Subset.antisymm ?_ y
    intro T i
    by_contra ng
    obtain ⟨x,xt,bj⟩ := (h T (mem_sdiff.mpr ⟨l i,ng⟩)).1
    obtain ⟨W,jw,xw⟩ := point_iff.mp bj
    have rel := touching_face (C:={x}) ((sz _ (l i)).trans (sz _ (s jw)).symm)
      (by rw [card_singleton,sz _ (l i)])
      (singleton_subset_iff.mpr xt) (singleton_subset_iff.mpr xw)
    exact ng ((z T i W (y jw) rel).symm ▸ jw)
  rw [e] at f
  have := f K t k b (by have := u r; omega)
  omega

/-- Exactly the k = 1 columns left after the minimum-degree skip in graphs.cpp. -/
def K1Range (G : Family α) :=
  let q := (pts G).card
  let e := G.card
  let three := ∃ x ∈ pts G, (Link x G).card = 3
  (q = 7 ∧ e ≤ 17) ∨ (q = 8 ∧ e ≤ 23) ∨
    (q = 9 ∧ (e ≤ 18 ∨ e ≤ 20 ∧ three)) ∨
    (q = 10 ∧ (e ≤ 19 ∨ e ≤ 22 ∧ three)) ∨ (q = 11 ∧ e ≤ 22)

def K1Witnesses : Prop :=
  ∀ G : Family (Fin 21), Uniform 2 G → Minimum G 3 → K1Range G → GraphWitness 1 G

theorem k1_from_witnesses (h : K1Witnesses) : K1Table := by
  intro G sz _ no st _ _ d
  have n : ¬K1Range G := fun r => witness_forbidden sz no st (h G sz d r)
  unfold K1Range at n
  dsimp only at n
  refine ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega,
    fun _ => by omega,fun _ => by omega,?_,?_⟩
  · intro q v
    by_contra! e
    exact n (.inr (.inr (.inl ⟨q,.inr ⟨by omega,v⟩⟩)))
  intro q v
  by_contra! e
  exact n (.inr (.inr (.inr (.inl ⟨q,.inr ⟨by omega,v⟩⟩))))

theorem no_leaf (sz : Uniform 2 G) (no : NoLinkReduction 1 G) : Minimum G 2 := by
  intro x i
  by_contra! h
  obtain ⟨A,a,z⟩ := point_iff.mp i
  have u : A.erase x ∈ Link x G := at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase z]⟩
  have d : (A.erase x).card ≤ ({A} : Family α).card := by
    rw [card_erase_of_mem z,sz _ a,card_singleton]
  have z1 := no {A} (singleton_subset_iff.mpr a) (by simp [Packed]) (singleton_nonempty _)
  rw [one_mul] at z1
  apply z1.not_ge
  apply witness_reduction sz (singleton_subset_iff.mpr a) d
  intro T j v
  obtain ⟨m,n⟩ := mem_sdiff.mp j
  obtain ⟨w,t,r⟩ := v
  obtain ⟨V,l,k⟩ := point_iff.mp r
  obtain rfl := mem_singleton.mp l
  have w' : w ≠ x := by
    intro e
    subst w
    have b : T.erase x ∈ Link x G :=
      at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase t]⟩
    have eq := congrArg (insert x) (card_le_one.mp (show (Link x G).card ≤ 1 by omega) _ b _ u)
    rw [insert_erase z,insert_erase t] at eq
    exact n (mem_singleton.mpr eq)
  exact ⟨w,t,mem_erase.mpr ⟨w',k⟩⟩

def K2Witnesses : Prop :=
  ∀ G : Family (Fin 12), Uniform 2 G → Minimum G 2 →
    8 ≤ (pts G).card → (pts G).card ≤ 9 → G.card ≤ 2*(pts G).card → GraphWitness 2 G

theorem k2_from_witnesses (h : K2Witnesses) : GraphEightNine := by
  intro G sz _ no st g b
  by_contra! r
  exact witness_forbidden sz no st (h _ sz (no_leaf sz no) g b (by omega))

/-- The two exact edge levels checked by the complementary graph enumeration. -/
def CutWitnesses : Prop :=
  ∀ Q : Family (Fin 12), Uniform 2 Q → (pts Q).card = 12 → Minimum Q 5 →
    ∀ p : ℕ, (p = 11 ∨ p = 12) → Q.card = 31 + 2*p →
      ∃ X, (internalEdges Q X).card < 2*p+1

theorem cuts_from_witnesses (h : CutWitnesses) : ShadowTwelve := by
  intro Q sz n d p t e
  by_contra! r
  have sub : Q ⊆ (pts Q).powersetCard 2 :=
    fun U i => mem_powersetCard.mpr ⟨inside_pts _ i,sz _ i⟩
  have bound : 31+2*p ≤ ((pts Q).powersetCard 2).card := by
    rw [card_powersetCard,n,show Nat.choose 12 2 = 66 by decide]
    omega
  obtain ⟨R,a,b,f⟩ := exists_subsuperset_card_eq sub (by omega) bound
  have u : Uniform 2 R := fun _ i => (mem_powersetCard.mp (b i)).2
  have eq : pts R = pts Q := by
    apply Subset.antisymm _ (pts_mono a)
    intro x i
    obtain ⟨U,j,k⟩ := point_iff.mp i
    exact (mem_powersetCard.mp (b j)).1 k
  have g : Minimum R 5 := by
    intro x i
    exact (d x (eq ▸ i)).trans (card_le_card (link_sub a))
  obtain ⟨X,z⟩ := h R u (eq ▸ n) g p t f
  exact z.not_ge ((e X).trans (card_le_card
    (show internalEdges Q X ⊆ internalEdges R X from
      fun _ i => mem_filter.mpr ⟨a (mem_filter.mp i).1,(mem_filter.mp i).2⟩)))

end

end Sauer.Links.Ten
