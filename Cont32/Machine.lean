module

public import Cont32.CellRules

/-! The automaton of Theorem 7.3. A cell holds a clock hand with N positions, the letter
it shows, and copies of the letters shown by its two neighbours. Its hand moves on by one
at rate N. The first move after a wrap also copies the two neighbours. The move that wraps
applies the simulated rule to the three stored letters, with a fair coin. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple line localRow)
open Seven (Paths MarkedRule timeMark Det Rand attach tick ticks)
open scoped Classical
noncomputable section

namespace Machine
variable (m : ℕ) {q : ℕ}

abbrev State (m q : ℕ) := Fin (2^m) × Word (q+1) × Word (q+1) × Word (q+1)

instance : NeZero (2^m) := ⟨by positivity⟩

/-- The word of a state: first the letter shown, then the rest. -/
abbrev bits (m q : ℕ) := (q+1)+(m+2*(q+1))

/-- Hand and copies in some order; nothing depends on it. -/
def hidden : Word (m+2*(q+1)) ≃ Fin (2^m) × Word (q+1) × Word (q+1) := Fintype.equivOfCardEq (by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
  ring)

/-- The states written as binary words. -/
def code : Word (bits m q) ≃ State m q :=
  ((Fin.appendEquiv (α := Bool) (q+1) (m+2*(q+1))).symm.trans ((Equiv.refl _).prodCongr (hidden m))).trans
    ⟨fun p => (p.2.1,p.1,p.2.2),fun s => (s.2.1,s.1,s.2.2),fun _ => rfl,fun _ => rfl⟩

variable (Tr : MarkedRule q)

/-- The next state of s between l and r, if the coin shows j. -/
def go (l s r : State m q) (j : Bool) : State m q :=
  (s.1+1,if s.1.val+1 = 2^m then attach (Tr (s.2.2.1,s.2.1,s.2.2.2)) j else s.2.1,
    if s.1 = 0 then (l.2.1,r.2.1) else s.2.2)

def move (r : Triple (bits m q)) (j : Bool) : Word (bits m q) :=
  (code m).symm (go m Tr (code m r.1) (code m r.2.1) (code m r.2.2) j)

def moves (r : Triple (bits m q)) : Set (Word (bits m q)) := {s | ∃ j, s = move m Tr r j}

def out (w : Word (bits m q)) : Word (q+1) := (code m w).2.1
def init (a : Word (q+1)) : Word (bits m q) := (code m).symm (0,a,a,a)
def hand (w : Word (bits m q)) : ℕ := (code m w).1.val

/-- The letter shown is a field of the state, as in the paper. -/
theorem out_field (w : Word (bits m q)) : out m w = w ∘ Fin.castAdd (m+2*(q+1)) := rfl

theorem out_init (a : Word (q+1)) : out m (init m a) = a := by simp [out,init]
theorem hand_init (a : Word (q+1)) : hand m (init m a) = 0 := by simp [hand,init]
theorem hand_lt (w : Word (bits m q)) : hand m w < 2^m := (code m w).1.isLt

variable {m Tr}

theorem hand_move (r : Triple (bits m q)) (j : Bool) :
    hand m (move m Tr r j) = if hand m r.2.1 + 1 = 2^m then 0 else hand m r.2.1 + 1 := by
  have e : hand m (move m Tr r j) = (((code m r.2.1).1+1 : Fin (2^m)):ℕ) := by
    simp only [hand,move,go,Equiv.apply_symm_apply]
  have h := hand_lt m r.2.1
  rw [e,Fin.val_add_eq_ite]
  change (if 2^m ≤ hand m r.2.1 + _ then hand m r.2.1 + _ - 2^m else hand m r.2.1 + _) = _
  rcases m with _ | m
  · have h : hand 0 r.2.1 = 0 := by simpa using h
    simp [h]
  · have o : ((1 : Fin (2^(m+1))):ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [o]
    by_cases c : hand (m+1) r.2.1 + 1 = 2^(m+1)
    · rw [ite_eq_left c,ite_eq_left c.ge]; omega
    · rw [ite_eq_right c,ite_eq_right (by omega)]

theorem out_move (r : Triple (bits m q)) (j : Bool) :
    out m (move m Tr r j) = if hand m r.2.1 + 1 = 2^m then
      attach (Tr ((code m r.2.1).2.2.1,out m r.2.1,(code m r.2.1).2.2.2)) j else out m r.2.1 := by
  simp only [out,move,go,Equiv.apply_symm_apply,hand]
  exact if_congr Iff.rfl rfl rfl

theorem store_move (r : Triple (bits m q)) (j : Bool) :
    (code m (move m Tr r j)).2.2 = if hand m r.2.1 = 0 then (out m r.1,out m r.2.2) else (code m r.2.1).2.2 := by
  simp only [out,move,go,Equiv.apply_symm_apply,hand]
  exact if_congr (Fin.val_eq_zero_iff (a := (code m r.2.1).1)).symm rfl rfl

theorem wrap_changes (mark : timeMark Tr) (r : Triple (bits m q)) (j : Bool) (h : hand m r.2.1 + 1 = 2^m) :
    out m (move m Tr r j) ≠ out m r.2.1 := by
  rw [out_move,ite_eq_left h]
  intro e
  exact mark ((code m r.2.1).2.2.1,out m r.2.1,(code m r.2.1).2.2.2) (by
    have := congrArg Det e
    rwa [Seven.det_attach] at this)

theorem moves_real (big : 1 ≤ m) (r : Triple (bits m q)) : r.2.1 ∉ moves m Tr r := by
  rintro ⟨j,e⟩
  have h := hand_move (Tr := Tr) r j
  rw [← e] at h
  have : 2 ≤ 2^m := by calc 2 = 2^1 := rfl
                         _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) big
  split at h <;> omega

/-! ### Counting the moves of one cell -/

variable (m Tr) in
def legal (w : Paths (bits m q)) (x : ℤ) (n : ℕ) : Prop := w (n+1) x = w n x ∨ tick (moves m Tr) x n w

variable (m Tr) in
def count (w : Paths (bits m q)) (x : ℤ) (a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico a b, if tick (moves m Tr) x j w then 1 else 0

variable {w : Paths (bits m q)} {x : ℤ}

theorem count_ticks (a l : ℕ) : ticks (moves m Tr) x a l (a+l) w = count m Tr w x a (a+l) := by
  rw [ticks,count,Finset.sum_Ico_eq_sum_range]
  simp

theorem count_mono {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : count m Tr w x b c ≤ count m Tr w x a d :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h k)

theorem count_succ {a b : ℕ} (h : a ≤ b) :
    count m Tr w x a (b+1) = count m Tr w x a b + if tick (moves m Tr) x b w then 1 else 0 := by
  rw [count,Finset.sum_Ico_succ_top h]; rfl

theorem count_self (a : ℕ) : count m Tr w x a a = 0 := by simp [count]

theorem center (n : ℕ) : (localRow line w n x).2.1 = w n x := by
  simp [localRow,line]

theorem sides (n : ℕ) : (localRow line w n x).1 = w n (x-1) ∧ (localRow line w n x).2.2 = w n (x+1) := by
  simp [localRow,line]

theorem hand_tick {n : ℕ} (t : tick (moves m Tr) x n w) :
    hand m (w (n+1) x) = if hand m (w n x) + 1 = 2^m then 0 else hand m (w n x) + 1 := by
  obtain ⟨j,e⟩ := t
  rw [e,hand_move,center]

/-- While the shown letter stays the hand only counts. -/
theorem hand_count (mark : timeMark Tr) {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j)
    (same : ∀ k, u ≤ k → k ≤ n → out m (w k x) = out m (w n x)) :
    hand m (w n x) = hand m (w u x) + count m Tr w x u n := by
  induction n, l using Nat.le_induction with
  | base => simp [count_self]
  | succ n l ih =>
    have s : out m (w n x) = out m (w (n+1) x) := same n l n.le_succ
    have i := ih (fun j a b => ok j a (by omega)) (fun k a b => (same k a (by omega)).trans s.symm)
    rw [count_succ l]
    by_cases t : tick (moves m Tr) x n w
    · rw [ite_eq_left t,hand_tick t]
      have nl : hand m (w n x) + 1 ≠ 2^m := by
        intro e
        obtain ⟨j,f⟩ := t
        apply wrap_changes mark (localRow line w n x) j (by rwa [center])
        rw [← f,center,s]
      rw [ite_eq_right nl,i]; omega
    · rw [ite_eq_right t]
      rcases ok n l (by omega) with e | e
      · rw [e,i]; rfl
      · exact absurd e t

/-- Nothing at all happens in a cell without moves. -/
theorem still {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j)
    (no : ∀ j, u ≤ j → j < n → ¬tick (moves m Tr) x j w) : w n x = w u x := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    rw [← ih (fun j a b => ok j a (by omega)) fun j a b => no j a (by omega)]
    exact (ok n l (by omega)).resolve_right (no n l (by omega))

/-- After its first move the cell keeps the copies made there until the hand is back at 0. -/
theorem stored {k n : ℕ} (l : k < n) (ok : ∀ j, k < j → j < n → legal m Tr w x j)
    (t : tick (moves m Tr) x k w) (z : hand m (w k x) = 0)
    (pos : ∀ j, k < j → j < n → hand m (w j x) ≠ 0) :
    (code m (w n x)).2.2 = (out m (w k (x-1)),out m (w k (x+1))) := by
  induction n, l using Nat.le_induction with
  | base =>
    obtain ⟨j,e⟩ := t
    rw [e,store_move,center,ite_eq_left z,(sides k).1,(sides k).2]
  | succ n l ih =>
    have i := ih (fun j a b => ok j a (by omega)) fun j a b => pos j a (by omega)
    rcases ok n l (by omega) with e | ⟨j,e⟩
    · rw [e,i]
    · rw [e,store_move,center,ite_eq_right (pos n l (by omega)),i]

end Machine
end
end Cont32
