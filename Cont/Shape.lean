module

public import Cont.Dates
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Rows given by predicates, and one lemma for each kind of event on them. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

/-- A row given by predicates: who is there, loads, right marks, left marks, links, and who gave to whom. -/
structure Shape where
  on : ℤ → Prop
  lev : ℤ → ℕ
  right : ℤ → Prop
  left : ℤ → Prop
  link : ℤ → Prop
  gave : ℤ → Prop
  took : ℤ → Prop

def Shape.cell (a : Shape) (i : ℤ) : Option Site :=
  if a.on i then some ⟨a.lev i,decide (a.right i),decide (a.left i)⟩ else none

def Shape.field (a : Shape) : Field := ⟨a.cell,a.link,a.gave,a.took⟩

theorem Shape.cell_on {a : Shape} {i : ℤ} (h : a.on i) :
    a.cell i = some ⟨a.lev i,decide (a.right i),decide (a.left i)⟩ := by simp [Shape.cell,h]

theorem Shape.cell_none {a : Shape} {i : ℤ} : a.cell i = none ↔ ¬a.on i := by simp [Shape.cell]

theorem Shape.cell_some {a : Shape} {i : ℤ} {z : Site} (h : a.cell i = some z) :
    a.on i ∧ z = ⟨a.lev i,decide (a.right i),decide (a.left i)⟩ := by
  by_cases o : a.on i
  · rw [Shape.cell_on o] at h
    exact ⟨o,(Option.some.inj h).symm⟩
  · rw [Shape.cell_none.mpr o] at h; cases h

/-- Two rows agree at a site. -/
def Same (a b : Shape) (i : ℤ) : Prop :=
  (a.on i ↔ b.on i) ∧ (a.on i → a.lev i = b.lev i ∧ (a.right i ↔ b.right i) ∧ (a.left i ↔ b.left i))

theorem Same.cell {a b : Shape} {i : ℤ} (h : Same a b i) : b.cell i = a.cell i := by
  obtain ⟨p,q⟩ := h
  by_cases o : a.on i
  · obtain ⟨x,y,z⟩ := q o
    simp [Shape.cell,o,p.mp o,x,y,z]
  · simp [Shape.cell,o,mt p.mpr o]

/-- What every row in the construction satisfies. -/
structure Shape.Fine (Q : ℤ) (a : Shape) : Prop where
  low : ∀ i, a.on i → 0 ≤ i
  high : ∀ i, a.on i → i < Q
  tie : ∀ i, a.link i → a.on i ∧ a.on (i+1)
  load : ∀ i, a.on i → a.lev i ≤ top
  given : ∀ i, a.gave i ∨ a.took i → a.on i ∧ a.on (i+1)

theorem Shape.on_iff {a : Shape} {i : ℤ} : a.field.cell i ≠ none ↔ a.on i := by
  rw [Ne,show a.field.cell i = a.cell i from rfl,Shape.cell_none,not_not]

theorem Shape.Fine.neat {Q : ℤ} {a : Shape} (h : a.Fine Q) : Neat Q a.field := by
  refine ⟨⟨fun i q => h.low i (Shape.on_iff.mp q),fun i q => h.high i (Shape.on_iff.mp q),
    fun i q => Shape.on_iff.mpr (h.tie i q).1,fun i q => Shape.on_iff.mpr (h.tie i q).2,
    fun i q => ?_,fun i q => ?_⟩,fun i z q => ?_⟩
  · exact (h.given i (.inl q)).imp Shape.on_iff.mpr Shape.on_iff.mpr
  · exact (h.given i (.inr q)).imp Shape.on_iff.mpr Shape.on_iff.mpr
  · obtain ⟨o,rfl⟩ := Shape.cell_some q
    exact h.load i o

variable {Q : ℤ} {a b c : Shape} {i : ℤ}

def still : Label := (fun _ => False,fun _ => False,False)

/-- Links and gifts are the same. -/
def Tied (a b : Shape) : Prop := b.link = a.link ∧ b.gave = a.gave ∧ b.took = a.took

theorem act_idle (h : ∀ i, Same a b i) (t : Tied a b) : Act Q a.field b.field still.1 still.2.1 :=
  .idle (fun _ => id) (fun _ => id) (funext fun i => (h i).cell) t.1 t.2.1 t.2.2

theorem update_cell (h : ∀ j, j ≠ i → Same a b j) (o : b.on i) :
    b.cell = Function.update a.cell i (some ⟨b.lev i,decide (b.right i),decide (b.left i)⟩) := by
  funext j
  by_cases e : j = i
  · subst e; simp [Shape.cell_on o]
  · simp [e,(h j e).cell]

theorem act_right (h : ∀ j, j ≠ i → Same a b j) (t : Tied a b) (o : a.on i) (o' : b.on i) (l : b.lev i = a.lev i)
    (r : b.right i) (s : b.left i ↔ a.left i) : Act Q a.field b.field still.1 still.2.1 :=
  .markRight i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (by simp [Shape.field,update_cell h o',l,r,s])
    t.1 t.2.1 t.2.2

theorem act_left (h : ∀ j, j ≠ i → Same a b j) (t : Tied a b) (o : a.on i) (o' : b.on i) (l : b.lev i = a.lev i)
    (r : b.right i ↔ a.right i) (s : b.left i) : Act Q a.field b.field still.1 still.2.1 :=
  .markLeft i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (by simp [Shape.field,update_cell h o',l,r,s])
    t.1 t.2.1 t.2.2

theorem low_right {n : ℕ} (h : i < Q-1 → a.link i ∧ a.lev (i+1) ≤ n) (fine : a.Fine Q) (w : Site)
    (q : a.field.cell (i+1) = some w) : w.lev ≤ n := by
  obtain ⟨o,rfl⟩ := Shape.cell_some q
  exact (h (by have := fine.high _ o; omega)).2

theorem low_left {n : ℕ} (h : 0 < i → a.link (i-1) ∧ a.lev (i-1) ≤ n) (fine : a.Fine Q) (w : Site)
    (q : a.field.cell (i-1) = some w) : w.lev ≤ n := by
  obtain ⟨o,rfl⟩ := Shape.cell_some q
  exact (h (by have := fine.low _ o; omega)).2

theorem act_clear_right (fine : a.Fine Q) (h : ∀ j, j ≠ i → Same a b j) (t : Tied a b) (o : a.on i) (o' : b.on i)
    (l : b.lev i = a.lev i) (r : ¬b.right i) (s : b.left i ↔ a.left i)
    (side : i < Q-1 → a.link i ∧ a.lev (i+1) ≤ a.lev i) : Act Q a.field b.field still.1 still.2.1 :=
  .clearRight i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (fun q => (side q).1) (low_right side fine)
    (by simp [Shape.field,update_cell h o',l,r,s]) t.1 t.2.1 t.2.2

theorem act_clear_left (fine : a.Fine Q) (h : ∀ j, j ≠ i → Same a b j) (t : Tied a b) (o : a.on i) (o' : b.on i)
    (l : b.lev i = a.lev i) (r : b.right i ↔ a.right i) (s : ¬b.left i)
    (side : 0 < i → a.link (i-1) ∧ a.lev (i-1) ≤ a.lev i) : Act Q a.field b.field still.1 still.2.1 :=
  .clearLeft i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (fun q => (side q).1) (low_left side fine)
    (by simp [Shape.field,update_cell h o',l,r,s]) t.1 t.2.1 t.2.2

theorem act_release (fine : a.Fine Q) (h : ∀ j, j ≠ i → Same a b j) (t : Tied a b) (o : a.on i) (o' : b.on i)
    (r : ¬b.right i) (s : ¬b.left i) (rs : i < Q-1 → a.link i ∧ a.lev (i+1) ≤ a.lev i)
    (ls : 0 < i → a.link (i-1) ∧ a.lev (i-1) ≤ a.lev i) : Act Q a.field b.field still.1 still.2.1 :=
  .release i _ (b.lev i) (fun _ => id) (fun _ => id) (Shape.cell_on o) (fun q => (rs q).1) (fun q => (ls q).1)
    (low_right rs fine) (low_left ls fine) (by simp [Shape.field,update_cell h o',r,s]) t.1 t.2.1 t.2.2

theorem act_join (h : ∀ j, Same a b j) (o : a.on i) (o' : a.on (i+1)) (l : ∀ j, b.link j ↔ a.link j ∨ j = i)
    (g : b.gave = a.gave) (k : b.took = a.took) : Act Q a.field b.field still.1 still.2.1 :=
  .join i (fun _ => id) (fun _ => id) (fun q => Shape.cell_none.mp q o) (fun q => Shape.cell_none.mp q o')
    (funext fun i => (h i).cell) l g k

theorem act_give (h : ∀ j, j ≠ i+1 → Same a b j) (o : a.on i) (r : ¬a.right i) (s : ¬a.left i) (small : a.lev i < top)
    (rear : a.link (i-1)) (free : ¬a.on (i+1)) (o' : b.on (i+1)) (v : b.lev (i+1) = a.lev i+1) (r' : ¬b.right (i+1))
    (s' : ¬b.left (i+1)) (new : b.link i) (l : ∀ j, j ≠ i → j ≠ i+1 → (b.link j ↔ a.link j)) (g : b.gave i)
    (g' : ∀ j, j ≠ i → (b.gave j ↔ a.gave j)) (k : b.took = a.took) : Act Q a.field b.field still.1 still.2.1 :=
  .give i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (by simp [r]) (by simp [s]) small rear
    (Shape.cell_none.mpr free) (by simp [Shape.field,update_cell h o',v,r',s']) new l g g' k

theorem act_back (h : ∀ j, j ≠ i-1 → Same a b j) (o : a.on i) (r : ¬a.right i) (s : ¬a.left i) (small : a.lev i < top)
    (rear : a.link i) (free : ¬a.on (i-1)) (o' : b.on (i-1)) (v : b.lev (i-1) = a.lev i+1) (r' : ¬b.right (i-1))
    (s' : ¬b.left (i-1)) (new : b.link (i-1)) (l : ∀ j, j ≠ i-1 → j ≠ i-2 → (b.link j ↔ a.link j)) (k : b.took (i-1))
    (k' : ∀ j, j ≠ i-1 → (b.took j ↔ a.took j)) (g : b.gave = a.gave) : Act Q a.field b.field still.1 still.2.1 :=
  .back i _ (fun _ => id) (fun _ => id) (Shape.cell_on o) (by simp [r]) (by simp [s]) small rear
    (Shape.cell_none.mpr free) (by simp [Shape.field,update_cell h o',v,r',s']) new l k k' g

theorem act_die {hr hl : ℤ → Prop} (kr : ∀ j, hr j → j = i-1 ∧ a.on j ∧ ¬a.link j) (kl : ∀ j, hl j → j = i+1 ∧ a.on j ∧ ¬a.link i)
    (o : a.on i) (op : (i < Q-1 ∧ ¬a.link i) ∨ (0 < i ∧ ¬a.link (i-1)))
    (mr : a.link i → a.link (i+1) → a.gave (i+1) → 0 < a.lev (i+1) → a.lev (i+1) < a.lev (i+2) → a.right (i+1))
    (ml : a.link (i-1) → a.link (i-2) → a.took (i-2) → 0 < a.lev (i-1) → a.lev (i-1) < a.lev (i-2) → a.left (i-1))
    (o' : ¬b.on i) (h : ∀ j, j ≠ i → j ≠ i-1 → j ≠ i+1 → Same a b j)
    (nr : Same a b (i-1) ∨ (hr (i-1) ∧ a.on (i-1) ∧ b.on (i-1) ∧ a.lev i ≤ a.lev (i-1) ∧ b.lev (i-1) = a.lev (i-1) ∧
      ¬b.right (i-1) ∧ (b.left (i-1) ↔ a.left (i-1))))
    (nl : Same a b (i+1) ∨ (hl (i+1) ∧ a.on (i+1) ∧ b.on (i+1) ∧ a.lev i ≤ a.lev (i+1) ∧ b.lev (i+1) = a.lev (i+1) ∧
      ¬b.left (i+1) ∧ (b.right (i+1) ↔ a.right (i+1))))
    (l : ∀ j, b.link j ↔ a.link j ∧ j ≠ i ∧ j ≠ i-1) (g : ∀ j, b.gave j ↔ a.gave j ∧ j ≠ i ∧ j ≠ i-1)
    (k : ∀ j, b.took j ↔ a.took j ∧ j ≠ i ∧ j ≠ i-1) : Act Q a.field b.field hr hl := by
  refine .die i _ (fun j q => ?_) (fun j q => ?_) (Shape.cell_on o) op (fun p q r z w hz hw u v => ?_)
    (fun p q r z w hz hw u v => ?_) (Shape.cell_none.mpr o') (fun j p q r => (h j p q r).cell)
    (nr.imp Same.cell ?_) (nl.imp Same.cell ?_) l g k
  · obtain ⟨p,q,r⟩ := kr j q
    exact ⟨p,fun e => Shape.cell_none.mp e q,r⟩
  · obtain ⟨p,q,r⟩ := kl j q
    exact ⟨p,fun e => Shape.cell_none.mp e q,r⟩
  · obtain ⟨_,rfl⟩ := Shape.cell_some hz
    obtain ⟨_,rfl⟩ := Shape.cell_some hw
    exact decide_eq_true (mr p q r u v)
  · obtain ⟨_,rfl⟩ := Shape.cell_some hz
    obtain ⟨_,rfl⟩ := Shape.cell_some hw
    exact decide_eq_true (ml p q r u v)
  · rintro ⟨x,p,p',y,z,u,v⟩
    exact ⟨x,_,Shape.cell_on p,y,(Shape.cell_on p').trans (by simp [z,u,v])⟩
  · rintro ⟨x,p,p',y,z,u,v⟩
    exact ⟨x,_,Shape.cell_on p,y,(Shape.cell_on p').trans (by simp [z,u,v])⟩

/-- Some sequence of good events leads from a to b, contains the listed ones, and has at most K odd ones. -/
def Via (Q : ℤ) (a b : Field) (Z : Set (Field × Label)) (K : ℕ) : Prop :=
  ∃ l, Path (Good Q) l a b ∧ (∀ z ∈ Z, z ∈ l) ∧ oddities l ≤ K

theorem Via.trans {a b c : Field} {Y Z : Set (Field × Label)} {J K : ℕ} (p : Via Q a b Y J) (q : Via Q b c Z K) :
    Via Q a c (Y ∪ Z) (J+K) := by
  obtain ⟨l,p,hl,k⟩ := p
  obtain ⟨m,q,hm,k'⟩ := q
  refine ⟨l++m,p.append q,fun z hz => List.mem_append.mpr (hz.imp (hl z) (hm z)),?_⟩
  unfold oddities at *
  rw [List.countP_append]; omega

theorem Via.mono {a b : Field} {Y Z : Set (Field × Label)} {J K : ℕ} (p : Via Q a b Y J) (h : Z ⊆ Y) (k : J ≤ K) :
    Via Q a b Z K := by
  obtain ⟨l,p,hl,k'⟩ := p
  exact ⟨l,p,fun z hz => hl z (h hz),k'.trans k⟩

theorem Via.refl (a : Field) : Via Q a a ∅ 0 := ⟨[],.nil a,by simp,by simp [oddities]⟩

theorem Via.act {e : Label} (fa : a.Fine Q) (fb : b.Fine Q) (n : ¬e.2.2) (h : Act Q a.field b.field e.1 e.2.1) :
    Via Q a.field b.field {(a.field,e)} 0 :=
  ⟨[(a.field,e)],.one e ⟨fa.neat,fb.neat,.inl ⟨n,h⟩⟩,by simp,by simp [oddities,n]⟩

theorem Via.odd {e : Label} (fa : a.Fine Q) (fb : b.Fine Q) (n : e.2.2) (h : Odd Q a.field b.field)
    (f : ¬Full Q a.field) (g : ¬Bare a.field) : Via Q a.field b.field {(a.field,e)} 1 :=
  ⟨[(a.field,e)],.one e ⟨fa.neat,fb.neat,.inr ⟨n,h,f,g⟩⟩,by simp,by simp [oddities,n]⟩

/-- Go through the sites 0,…,Q-1. -/
theorem Via.sweep (G : ℤ → Field) (Z : ℤ → Set (Field × Label)) (K : ℤ → ℕ) (q0 : 0 ≤ Q)
    (h : ∀ i, 0 ≤ i → i < Q → Via Q (G i) (G (i+1)) (Z i) (K i)) :
    Via Q (G 0) (G Q) {z | ∃ i, 0 ≤ i ∧ i < Q ∧ z ∈ Z i} ((Finset.range Q.toNat).sum fun i => K i) := by
  have main (k : ℕ) (hk : (k:ℤ) ≤ Q) : Via Q (G 0) (G k) {z | ∃ i, 0 ≤ i ∧ i < (k:ℤ) ∧ z ∈ Z i} ((Finset.range k).sum fun i => K i) := by
    induction k with
    | zero => exact (Via.refl _).mono (by rintro z ⟨i,a,b,_⟩; simp at b; omega) (by simp)
    | succ k ih =>
      have := (ih (by push_cast at hk; omega)).trans (h k (by omega) (by push_cast at hk; omega))
      push_cast
      refine this.mono ?_ (by rw [Finset.sum_range_succ])
      rintro z ⟨i,a,b,c⟩
      by_cases e : i = k
      · subst e; exact .inr c
      · exact .inl ⟨i,a,by omega,c⟩
  have := main Q.toNat (by omega)
  rwa [show ((Q.toNat : ℕ) : ℤ) = Q by omega] at this

theorem Via.sweep0 (G : ℤ → Field) (q0 : 0 ≤ Q) (h : ∀ i, 0 ≤ i → i < Q → Via Q (G i) (G (i+1)) ∅ 0) :
    Via Q (G 0) (G Q) ∅ 0 :=
  (Via.sweep G (fun _ => ∅) (fun _ => 0) q0 h).mono (Set.empty_subset _) (by simp)

/-- Only one site counts. -/
theorem one_site (n : ℕ) (c : ℤ) (p : Prop) : ((Finset.range n).sum fun i => if (i:ℤ) = c ∧ p then 1 else 0) ≤ if p then 1 else 0 := by
  by_cases h : p
  · simp only [h,and_true,ite_true]
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr fun a x b y => ?_
    have x := (Finset.mem_filter.mp x).2; have y := (Finset.mem_filter.mp y).2
    omega
  · simp [h]

end
end Gacs.Paper.SteadyBirth.Erosion
