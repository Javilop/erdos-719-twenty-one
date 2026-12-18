import Decomposition

/- Lower bounds for the tetrahedron-free extremal number. The same three-colour rule works at all orders. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Turan

variable {n : ℕ}

def good (i j k : Fin 3) : Bool :=
  (i != j && j != k && k != i) ||
  (i == j && k.val == (i.val+1)%3) ||
  (j == k && i.val == (j.val+1)%3) ||
  (k == i && j.val == (k.val+1)%3)

theorem symm : ∀ i j k, good i j k →
    good i k j ∧ good j i k ∧ good j k i ∧ good k i j ∧ good k j i := by
  decide +kernel

theorem forbidden : ∀ i j k l, good i j k → good i j l →
    good i k l → good j k l → False := by
  decide +kernel

def col (a : Fin n) : Fin 3 := ⟨a.val%3,by omega⟩

structure Row (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n

def row (t : Row n) := ({t.a,t.b,t.c} : Finset (Fin n))

def key (t : Row n) := 2^t.a.val + 2^t.b.val + 2^t.c.val

def valid : ℕ → List (Row n) → Bool
  | _,[] => true
  | l,t::ts => l < key t && t.a.val < t.b.val && t.b.val < t.c.val &&
      good (col t.a) (col t.b) (col t.c) && valid (key t) ts

def num (S : Finset (Fin n)) := ∑ x ∈ S, (2:ℕ)^x.val

def clean (S : Finset (Fin n)) :=
  ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
    S = {x,y,z} → good (col x) (col y) (col z)

theorem row_clean {a b c : Fin n} (g : good (col a) (col b) (col c)) :
    clean {a,b,c} := by
  intro x y z h i j e
  have p : x ∈ ({a,b,c} : Finset (Fin n)) := by rw [e]; simp
  have q : y ∈ ({a,b,c} : Finset (Fin n)) := by rw [e]; simp
  have r : z ∈ ({a,b,c} : Finset (Fin n)) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at p q r
  obtain ⟨u,v,w,d,f⟩ := symm _ _ _ g
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
    rcases r with rfl|rfl|rfl <;> first | assumption | contradiction

def rows (l : List (Row n)) := (l.map row).toFinset

theorem valid_spec {l : ℕ} {a : List (Row n)} (h : valid l a) :
    (rows a).card = a.length ∧ ∀ S ∈ rows a, l < num S ∧ S.card = 3 ∧ clean S := by
  induction a generalizing l with
  | nil => simp [rows]
  | cons t ts ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨lt,ab⟩,bc⟩,ok⟩,tail⟩ := h
    have u : t.a ≠ t.b := by omega
    have v : t.a ≠ t.c := by omega
    have w : t.b ≠ t.c := by omega
    have k : num (row t) = key t := by simp [num,key,row,u,v,w,add_assoc]
    obtain ⟨count,all⟩ := ih tail
    have fresh : row t ∉ rows ts := fun z => (Nat.lt_irrefl _) (k ▸ (all _ z).1)
    rw [show rows (t::ts) = insert (row t) (rows ts) by simp [rows]]
    refine ⟨by rw [card_insert_of_notMem fresh,count,List.length_cons],?_⟩
    intro S hs
    rcases mem_insert.mp hs with rfl|r
    · exact ⟨k.symm ▸ lt,card_eq_three.mpr ⟨_,_,_,u,v,w,rfl⟩,row_clean ok⟩
    exact ⟨lt_trans lt (all _ r).1,(all _ r).2⟩

theorem lower {a : List (Row n)} (h : valid 0 a) :
    a.length ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨count,all⟩ := valid_spec h
  rw [←count]
  have gen : ∀ P : Family (Fin n) → Prop, P (rows a) →
      (rows a).card ≤ Hypergraph.extremalNumber n 3 P := by
    intro P hp
    unfold Hypergraph.extremalNumber
    apply Finset.le_sup (f:=Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun S z =>
      mem_powersetCard.mpr ⟨subset_univ _,(all _ z).2.1⟩),hp⟩
  apply gen (fun H => ¬ H.ContainsCompleteHypergraph 3 4)
  rintro ⟨U,hu,inc⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp hu
  have get : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ({x,y,z} : Finset (Fin n)) ⊆ {a,b,c,d} → good (col x) (col y) (col z) := by
    intro x y z p q r sub
    have o := all _ (inc (mem_powersetCard.mpr ⟨sub,card_eq_three.mpr ⟨_,_,_,p,q,r,rfl⟩⟩))
    exact o.2.2 x y z p q r rfl
  exact forbidden _ _ _ _ (get _ _ _ ab ac bc (by simp))
    (get _ _ _ ab ad bd (by simp)) (get _ _ _ ac ad cd (by simp))
    (get _ _ _ bc bd cd (by simp))

end Turan

end Sauer.Links
