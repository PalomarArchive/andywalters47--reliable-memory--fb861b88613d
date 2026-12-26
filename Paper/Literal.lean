module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith

/-! The growth rule of 14.4 taken word for word.

Algorithm 14.14 lets a germ cell offer a new cell only on its own side of the centre, and `sign(Addr - Q/2 - 0.1)`
puts the centre itself on the left. Algorithm 14.15 allows the offer only in the direction `Grow-dir`. The centre
computes that direction from the two ends of the germ, and by p. 136 it chooses the right one if they are equal.
In a germ of one cell they are equal. So its only cell may offer on the left and wants to grow on the right.

This file states the consequence for a whole row of cells. A step is given by what the rules permit, so every cell
may act or wait at every step, and the contest between germs, the lengths of the stages, the random bits, the ages
and the recorded sizes are arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Literal

/-- What the germ rules read and write. Addresses are relative to the centre `Q/2`. The value `true` stands for the
right side. `offer j` is the statement `Kind_j = Germ`. -/
structure State (Color : Type*) where
  germ : Bool
  addr : ℤ
  color : Color
  lo : ℤ
  hi : ℤ
  size : ℤ
  dir : Bool
  offer : Bool → Bool

variable {Color : Type*}

abbrev Row (Color : Type*) := ℤ → State Color

def sgn (j : Bool) : ℤ := if j then 1 else -1

/-- The side on which a cell may offer. In Algorithm 14.14 it is `sign(Addr - Q/2 - 0.1)`, so the side of the centre is
the left one, `mid = false`. The other value is there for comparison. -/
def half (mid : Bool) (a : ℤ) : Bool := if a = 0 then mid else decide (0 < a)

/-- The neighbour in direction `j` is the next cell of the same germ. -/
def Sibling (c : Row Color) (x : ℤ) (j : Bool) : Prop :=
  (c (x + sgn j)).germ = true ∧ (c (x + sgn j)).addr = (c x).addr + sgn j

/-- The value given to a recorded end by Algorithm 14.12: the own address at an edge, else the neighbour's value. -/
def Passed (c : Row Color) (x : ℤ) (j : Bool) (e : State Color → ℤ) (v : ℤ) : Prop :=
  (¬Sibling c x j ∧ v = (c x).addr) ∨ (Sibling c x j ∧ v = e (c (x + sgn j)))

/-- The steps which the rules permit at `x`. `mid` is the side of the centre, and `side` is the choice of the direction from the two recorded ends. -/
inductive Move (mid : Bool) (side : ℤ → ℤ → Bool) (c : Row Color) (x : ℤ) (s : State Color) : Prop
  /-- no change -/
  | wait (h : s = c x)
  /-- a latent cell becomes a germ of one cell and keeps its colour -/
  | birth (h : (c x).germ = false) (g : s.germ = true) (a : s.addr = 0) (l : s.lo = 0) (r : s.hi = 0)
      (d : s.dir = side 0 0) (k : s.color = (c x).color) (o : ∀ j, s.offer j = false)
  /-- a cell dies and keeps its colour -/
  | death (g : s.germ = false) (k : s.color = (c x).color) (o : ∀ j, s.offer j = false)
  /-- Algorithm 14.16: the cell becomes a sibling of a neighbour which offers (the contest is left out) -/
  | adapt (j : Bool) (n : (c (x + sgn j)).germ = true) (h : (c (x + sgn j)).offer (!j) = true)
      (g : s.germ = true) (a : s.addr = (c (x + sgn j)).addr - sgn j) (k : s.color = (c (x + sgn j)).color)
  /-- Algorithms 14.12, 14.14 and 14.15 in a germ cell -/
  | act (h : (c x).germ = true) (g : s.germ = true) (a : s.addr = (c x).addr) (k : s.color = (c x).color)
      (l : s.lo = (c x).lo ∨ Passed c x false State.lo s.lo)
      (r : s.hi = (c x).hi ∨ Passed c x true State.hi s.hi)
      (d : s.dir = (c x).dir ∨ ((c x).addr = 0 ∧ s.dir = side (c x).lo (c x).hi) ∨
        ((c x).addr ≠ 0 ∧ s.dir = (c (x + sgn !(half mid (c x).addr))).dir))
      (o : ∀ j, s.offer j = true → j = half mid (c x).addr ∧ j = (c x).dir ∧ |(c x).addr| < (c x).size)

/-- One step of the row, with independent clocks. -/
def Step (mid : Bool) (side : ℤ → ℤ → Bool) (c c' : Row Color) : Prop := ∀ x, Move mid side c x (c' x)

/-- Every germ of the row has one cell, and nobody offers. -/
def Single (c : Row Color) : Prop :=
  ∀ x, (∀ j, (c x).offer j = false) ∧
    ((c x).germ = true → (c x).addr = 0 ∧ (c x).lo = 0 ∧ (c x).hi = 0 ∧ (c x).dir = true)

/-- A row of latent cells, for example the homogeneous start in the proof of Theorem 3.1. -/
theorem single_of_latent {c : Row Color} (h : ∀ x, (c x).germ = false) (o : ∀ x j, (c x).offer j = false) :
    Single c := fun x => ⟨o x,fun g => by rw [h x] at g; exact absurd g (by decide)⟩

theorem single_step {side : ℤ → ℤ → Bool} (tie : side 0 0 = true) {c c' : Row Color} (h : Single c)
    (g : Step false side c c') : Single c' ∧ ∀ x, (c' x).color = (c x).color := by
  have key (x : ℤ) : ((∀ j, (c' x).offer j = false) ∧ ((c' x).germ = true →
      (c' x).addr = 0 ∧ (c' x).lo = 0 ∧ (c' x).hi = 0 ∧ (c' x).dir = true)) ∧ (c' x).color = (c x).color := by
    rcases g x with e|⟨-,-,a,l,r,d,k,o⟩|⟨g,k,o⟩|⟨j,-,o,-,-,-⟩|⟨t,-,a,k,l,r,d,o⟩
    · rw [e]; exact ⟨h x,rfl⟩
    · exact ⟨⟨o,fun _ => ⟨a,l,r,d.trans tie⟩⟩,k⟩
    · exact ⟨⟨o,fun z => by rw [g] at z; exact absurd z (by decide)⟩,k⟩
    · rw [(h _).1] at o; exact absurd o (by decide)
    · obtain ⟨a0,l0,r0,d0⟩ := (h x).2 t
      have none (j : Bool) : ¬Sibling c x j := by
        rintro ⟨p,q⟩
        rw [((h _).2 p).1,a0] at q
        cases j <;> simp [sgn] at q
      refine ⟨⟨fun j => ?_,fun _ => ⟨a.trans a0,?_,?_,?_⟩⟩,k⟩
      · by_contra no
        obtain ⟨p,q,-⟩ := o j (Bool.eq_true_of_not_eq_false no)
        rw [a0] at p
        rw [p,d0] at q
        exact absurd q (by decide)
      · rcases l with l|⟨-,l⟩|⟨p,-⟩
        · exact l.trans l0
        · exact l.trans a0
        · exact absurd p (none _)
      · rcases r with r|⟨-,r⟩|⟨p,-⟩
        · exact r.trans r0
        · exact r.trans a0
        · exact absurd p (none _)
      · rcases d with d|⟨-,d⟩|⟨p,-⟩
        · exact d.trans d0
        · rw [d,l0,r0]; exact tie
        · exact absurd a0 p
  exact ⟨fun x => (key x).1,fun x => (key x).2⟩

/-- **Word for word, no germ ever grows.** Start with latent cells or with germs of one cell. Whatever the clocks, the
bits, the stages and the recorded sizes are, every germ has one cell at every time, no cell ever offers a new one, and
no cell ever takes a colour from another. Of the choice of the direction only the printed tie-break is used, so it does
not matter whether `argmin` compares the addresses of the ends or their distances from the centre. -/
theorem never_grows {side : ℤ → ℤ → Bool} (tie : side 0 0 = true) (c : ℕ → Row Color) (start : Single (c 0))
    (run : ∀ i, Step false side (c i) (c (i+1))) (i : ℕ) (x : ℤ) :
    ((c i x).germ = true → (c i x).addr = 0) ∧ (∀ j, (c i x).offer j = false) ∧
      (c i x).color = (c 0 x).color := by
  have a : Single (c i) ∧ (c i x).color = (c 0 x).color := by
    induction i with
    | zero => exact ⟨start,rfl⟩
    | succ i ih =>
      have k := single_step tie ih.1 (run i)
      exact ⟨k.1,(k.2 x).trans ih.2⟩
  exact ⟨fun g => ((a.1 x).2 g).1,(a.1 x).1,a.2⟩

/-- The choice as printed on p. 135, for the addresses of the ends and for their distances from the centre. -/
theorem printed_tie : (fun l h : ℤ => decide (h ≤ l)) 0 0 = true ∧ (fun l h : ℤ => decide (h ≤ -l)) 0 0 = true := by
  constructor <;> decide

/-- For comparison: if the centre may offer on the right, then a row of germs of one cell can grow in two steps. So the
side of the centre is the reason, and not a restriction built into `Step`. -/
theorem grows_otherwise (k : Color) :
    ∃ c c' c'' : Row Color, Single c ∧ Step true (fun l h => decide (h ≤ l)) c c' ∧
      Step true (fun l h => decide (h ≤ l)) c' c'' ∧
      (c'' 0).germ = true ∧ (c'' 0).addr = 0 ∧ (c'' 1).germ = true ∧ (c'' 1).addr = 1 := by
  let p : State Color := ⟨true,0,k,0,0,1,true,fun _ => false⟩
  let b : State Color := ⟨true,0,k,0,0,1,true,fun j => j⟩
  let n : State Color := ⟨true,1,k,0,0,1,true,fun _ => false⟩
  refine ⟨fun _ => p,fun _ => b,fun x => if x = 1 then n else b,fun _ => ⟨fun _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,
    fun _ => ?_,fun x => ?_,rfl,rfl,rfl,rfl⟩
  · refine .act rfl rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl) fun j h => ?_
    have h : j = true := h
    subst h
    exact ⟨rfl,rfl,by change |(0:ℤ)| < 1; norm_num⟩
  · by_cases e : x = 1
    · simp only [e,ite_true]
      exact .adapt false rfl rfl rfl rfl rfl
    · simp only [e,ite_false]
      exact .wait rfl

end Gacs.Paper.Literal
