module

public import Gacs.Paper.S02.Rates
public import Mathlib.Order.Interval.Finset.Defs

/-! Theorem 3.2 with one fixed rate matrix, step 2. Combinatorics of sparse damage, without any probability.
A tree of rank j is a set of 2^j damaged tiles with disjoint windows, arranged in j levels.
If every point of a connected path lies near a tree, at a distance allowed for its rank, then a long path
has a tree of high rank near its starting point. -/

@[expose] public section

namespace Strong32

abbrev Tile := ℤ × ℤ

/-- Distance at most d in both coordinates. -/
def near (d : ℕ) (p q : Tile) : Prop := |p.1-q.1| ≤ d ∧ |p.2-q.2| ≤ d

theorem near_refl (d : ℕ) (p : Tile) : near d p p := by simp [near]
theorem near.symm {d : ℕ} {p q : Tile} (h : near d p q) : near d q p := by
  unfold near at *; rwa [abs_sub_comm q.1,abs_sub_comm q.2]
theorem near.trans {a b : ℕ} {p q r : Tile} (h : near a p q) (k : near b q r) : near (a+b) p r := by
  unfold near at *
  push_cast
  constructor
  · linarith [abs_sub_le p.1 q.1 r.1,h.1,k.1]
  · linarith [abs_sub_le p.2 q.2 r.2,h.2,k.2]
theorem near.mono {a b : ℕ} {p q : Tile} (h : near a p q) (k : a ≤ b) : near b p q :=
  ⟨h.1.trans (by exact_mod_cast k),h.2.trans (by exact_mod_cast k)⟩

/-- The distances. Windows of two tiles can clash up to w. A tree of rank j is trusted up to r j,
its two halves of rank j lie within gap j, and rho j is the length of a path which forces rank j. -/
structure Scale where
  w : ℕ
  r : ℕ → ℕ
  gap : ℕ → ℕ
  span : ℕ → ℕ
  rho : ℕ → ℕ
  span_zero : span 0 = 0
  span_step : ∀ j, gap j + span j ≤ span (j+1)
  rho_step : ∀ j, 3*rho j+2*r j+2*span j+w+1 ≤ rho (j+1)
  gap_wide : ∀ j, rho (j+1)+rho j+2*r j ≤ gap j

variable (S : Scale) (clash : Tile → Tile → Prop) (D : Set Tile)

inductive Tree : ℕ → Tile → Finset Tile → Prop
  | leaf (p : Tile) (h : p ∈ D) : Tree 0 p {p}
  | fork (j : ℕ) (p q : Tile) (A B : Finset Tile) (left : Tree j p A) (right : Tree j q B)
      (close : near (S.gap j) p q) (apart : ∀ a ∈ A, ∀ b ∈ B, ¬clash a b) : Tree (j+1) p (A ∪ B)

variable {S clash D}

theorem Scale.grow (S : Scale) (j : ℕ) : S.rho j ≤ S.rho (j+1) := by have := S.rho_step j; omega

theorem Tree.dirty {j : ℕ} {p : Tile} {A : Finset Tile} (t : Tree S clash D j p A) : ∀ a ∈ A, a ∈ D := by
  induction t with
  | leaf p h => intro a m; rwa [Finset.mem_singleton.mp m]
  | fork j p q A B _ _ _ _ x y => intro a m; exact (Finset.mem_union.mp m).elim (x a) (y a)

theorem Tree.inside {j : ℕ} {p : Tile} {A : Finset Tile} (t : Tree S clash D j p A) :
    ∀ a ∈ A, near (S.span j) p a := by
  induction t with
  | leaf p h => intro a m; rw [Finset.mem_singleton.mp m]; exact near_refl _ _
  | fork j p q A B _ _ c _ x y =>
    intro a m
    rcases Finset.mem_union.mp m with h|h
    · exact (x a h).mono (by have := S.span_step j; omega)
    · exact (c.trans (y a h)).mono (S.span_step j)

/-- Leaves have pairwise disjoint windows, and there are 2^j of them. -/
theorem Tree.apart (sym : ∀ a b, clash a b → clash b a) {j : ℕ} {p : Tile} {A : Finset Tile}
    (t : Tree S clash D j p A) : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬clash a b := by
  induction t with
  | leaf p h => intro a m b n e; exact absurd ((Finset.mem_singleton.mp m).trans (Finset.mem_singleton.mp n).symm) e
  | fork j p q A B _ _ _ f x y =>
    intro a m b n e
    rcases Finset.mem_union.mp m with h|h <;> rcases Finset.mem_union.mp n with k|k
    · exact x a h b k e
    · exact f a h b k
    · exact fun c => f b k a h (sym _ _ c)
    · exact y a h b k e

theorem Tree.card (self : ∀ a, clash a a) {j : ℕ} {p : Tile} {A : Finset Tile}
    (t : Tree S clash D j p A) : A.card = 2^j := by
  induction t with
  | leaf p h => simp
  | fork j p q A B _ _ _ f x y =>
    rw [Finset.card_union_of_disjoint,x,y,pow_succ,mul_two]
    exact Finset.disjoint_left.mpr fun a h k => f a h a k (self a)

variable (S clash D) in
/-- The point z is explained by a tree of some rank at a trusted distance. -/
def Explained (z : Tile) : Prop := ∃ j p A, Tree S clash D j p A ∧ near (S.r j) z p

/-- **A long explained path has a tree of high rank near its start.** -/
theorem confined (local_ : ∀ a b, clash a b → near S.w a b) (z : ℕ → Tile) (step : ∀ i, near 1 (z i) (z (i+1))) (m : ℕ) (J : ℕ) :
    ∀ i₀ ≤ m, (∀ i, i₀ ≤ i → i ≤ m → Explained S clash D (z i)) → (J = 0 ∨ ¬near (S.rho J) (z i₀) (z m)) →
      ∃ j p A, J ≤ j ∧ Tree S clash D j p A ∧ near (S.rho J+S.r j) (z i₀) p := by
  classical
  induction J with
  | zero =>
    intro i₀ le cov _
    obtain ⟨j,p,A,t,n⟩ := cov i₀ le_rfl le
    exact ⟨j,p,A,Nat.zero_le _,t,n.mono (Nat.le_add_left _ _)⟩
  | succ J ih =>
    intro i₀ le cov far
    replace far := far.resolve_left (Nat.succ_ne_zero J)
    have st := S.rho_step J
    have gp := S.gap_wide J
    obtain ⟨j,p,A,lj,t,n⟩ := ih i₀ le cov (.inr fun h => far (h.mono (S.grow J)))
    rcases Nat.lt_or_ge J j with hj|hj
    · exact ⟨j,p,A,hj,t,n.mono (by omega)⟩
    obtain rfl : j = J := le_antisymm hj lj
    let d := S.rho (j+1)-S.rho j-1
    have ex : ∃ i, i₀ ≤ i ∧ ¬near d (z i₀) (z i) := ⟨m,le,fun h => far (h.mono (by omega))⟩
    set i₁ := Nat.find ex with hi
    obtain ⟨l₁,f₁⟩ := Nat.find_spec ex
    rw [← hi] at l₁ f₁
    have u₁ : i₁ ≤ m := Nat.find_min' ex ⟨le,fun h => far (h.mono (by omega))⟩
    have ne : i₀ ≠ i₁ := by rintro e; exact f₁ (e ▸ near_refl _ _)
    have close : near (d+1) (z i₀) (z i₁) := by
      obtain ⟨k,hk⟩ : ∃ k, i₁ = k+1 := ⟨i₁-1,by omega⟩
      have q := Nat.find_min ex (m := k) (by omega)
      push Not at q
      rw [hk]
      exact (q (by omega)).trans (step k)
    obtain ⟨j',q,B,lj',t',n'⟩ := ih i₁ u₁ (fun i a b => cov i (l₁.trans a) b)
      (.inr fun h => far ((close.trans h).mono (by omega)))
    rcases Nat.lt_or_ge j j' with hj'|hj'
    · exact ⟨j',q,B,hj',t',(close.trans n').mono (by omega)⟩
    obtain rfl : j' = j := le_antisymm hj' lj'
    refine ⟨j'+1,p,A ∪ B,le_rfl,.fork j' p q A B t t' ?_ ?_,n.mono (by omega)⟩
    · exact ((n.symm.trans close).trans n').mono (by omega)
    · intro a ha b hb c
      have h : near (S.span j'+S.w+S.span j') p q :=
        ((t.inside a ha).trans (local_ a b c)).trans (t'.inside b hb).symm
      exact f₁ (((n.trans h).trans n'.symm).mono (by omega))

/-! Counting the trees at a given root. -/
def box (d : ℕ) (p : Tile) : Finset Tile :=
  Finset.Icc (p.1-d) (p.1+d) ×ˢ Finset.Icc (p.2-d) (p.2+d)

theorem mem_box {d : ℕ} {p q : Tile} : q ∈ box d p ↔ near d p q := by
  simp only [box,near,Finset.mem_product,Finset.mem_Icc,abs_le]
  constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> omega

theorem card_box (d : ℕ) (p : Tile) : (box d p).card = (2*d+1)^2 := by
  simp only [box,Finset.card_product,Int.card_Icc]
  rw [sq]; congr 1 <;> omega

variable (S clash) in
open Classical in
noncomputable def grown : ℕ → Tile → Finset (Finset Tile)
  | 0,p => {{p}}
  | j+1,p => (box (S.gap j) p).biUnion fun q => (grown j p ×ˢ grown j q).image fun u => u.1 ∪ u.2

theorem Tree.counted {j : ℕ} {p : Tile} {A : Finset Tile} (t : Tree S clash D j p A) : A ∈ grown S j p := by
  classical
  induction t with
  | leaf p h => simp [grown]
  | fork j p q A B _ _ c _ x y =>
    rw [grown,Finset.mem_biUnion]
    exact ⟨q,mem_box.mpr c,Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨x,y⟩,rfl⟩⟩

variable (S) in
def many : ℕ → ℕ
  | 0 => 1
  | j+1 => (2*S.gap j+1)^2*(many j)^2

theorem grown_card (j : ℕ) (p : Tile) : (grown S j p).card ≤ many S j := by
  classical
  induction j generalizing p with
  | zero => simp [grown,many]
  | succ j ih =>
    rw [grown,many,← card_box (S.gap j) p,← smul_eq_mul]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul (ih p) (ih q)

end Strong32
#print axioms Strong32.confined
#print axioms Strong32.grown_card
