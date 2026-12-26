module

public import Gacs.StrongStatement
public import Mathlib.Data.ZMod.Basic

/-! Gács, math/0003117v2, §2.1, pp. 12–13. Coordinates are
space first. Integer rows are held on half-open unit intervals.
Definition 2.4 is imposed at positive integer dates. We also
prove the recurrence at every real date with a predecessor. -/

@[expose] public section

namespace Gacs.Paper
open scoped NNReal
noncomputable section

abbrev Sites (m : ℕ) := ZMod m
abbrev Time := ℝ≥0
abbrev Config (X S : Type) := X → S
abbrev History (X S : Type) := X → Time → S
abbrev Rows (X S : Type) := ℕ → Config X S
abbrev Transition (S : Type) := S × S × S → S

variable {X S : Type}

/-- Modulus zero denotes the whole integer line. -/
theorem infinite_sites : Sites 0 = ℤ := rfl

def space (V : Set (X × Time)) := Prod.fst '' V
def times (V : Set (X × Time)) := Prod.snd '' V

def atTime (h : History X S) (t : Time) : Config X S := fun x => h x t

def leftValue (h : History X S) (x : X) (v : Time) (s : S) :=
  ∃ u < v, ∀ t, u < t → t < v → h x t = s

def switch (h : History X S) (x : X) (v : Time) :=
  v = 0 ∨ ∃ s, leftValue h x v s ∧ h x v ≠ s

def hold (r : Rows X S) : History X S := fun x t => r ⌊t⌋₊ x
def sample (h : History X S) : Rows X S := fun n => atTime h n
def discrete (h : History X S) := ∀ x t, h x t = h x ⌊t⌋₊

/-- Sampling a history held between successive integers gives
back all the original rows. -/
theorem sample_hold (r : Rows X S) : sample (hold r) = r := by
  funext n x
  simp only [sample,atTime,hold,Nat.floor_natCast]

/-- A discrete history is determined by its integer rows. -/
theorem hold_sample {h : History X S} (hd : discrete h) : hold (sample h) = h := by
  funext x t
  exact (hd x t).symm

/-- Between integer dates the held row has exactly the value
at the left-hand integer endpoint. -/
theorem held_discrete (r : Rows X S) : discrete (hold r) := by
  intro x t
  simp only [hold,Nat.floor_natCast]

/-- The left-hand state in (2.5), if it exists, is unique. -/
theorem left_unique {h : History X S} {x : X} {v : Time} {s s' : S}
    (a : leftValue h x v s) (b : leftValue h x v s') : s = s' := by
  obtain ⟨u,hu,e⟩ := a
  obtain ⟨w,hw,f⟩ := b
  obtain ⟨t,l,r⟩ := exists_between (max_lt hu hw)
  exact (e t ((le_max_left _ _).trans_lt l) r).symm.trans
    (f t ((le_max_right _ _).trans_lt l) r)

/-- Immediately before a positive integer the left-hand
state is exactly the preceding discrete row. -/
theorem predecessor (r : Rows X S) (x : X) (n : ℕ) :
    leftValue (hold r) x (n+1) (r n x) := by
  refine ⟨n,lt_add_one _,fun t l u => ?_⟩
  rw [hold,(Nat.floor_eq_iff (zero_le : (0 : Time) ≤ t)).mpr ⟨l.le,u⟩]

/-- The held history has no switches strictly between integer
dates, as required in Definition 2.3. -/
theorem switches_integer {h : History X S} (hd : discrete h)
    {x : X} {v : Time} (change : switch h x v) : ∃ n : ℕ, v = n := by
  rcases change with zero | ⟨s,old,ne⟩
  · exact ⟨0,by simpa using zero⟩
  refine ⟨⌊v⌋₊,?_⟩
  by_contra e
  have low := lt_of_le_of_ne (Nat.floor_le (zero_le : (0 : Time) ≤ v)) (Ne.symm e)
  apply ne
  apply left_unique _ old
  refine ⟨_,low,fun t l u => ?_⟩
  have eq : ⌊t⌋₊ = ⌊v⌋₊ := (Nat.floor_eq_iff (zero_le : (0 : Time) ≤ t)).mpr
    ⟨l.le,u.trans (Nat.lt_floor_add_one _)⟩
  rw [hd x t,hd x v,eq]

variable [Add X] [Sub X] [One X]

def triple (a : Config X S) (x : X) := (a (x-1),a x,a (x+1))
def nextRow (Tr : Transition S) (a : Config X S) : Config X S :=
  fun x => Tr (triple a x)

def evolve (Tr : Transition S) (a : Config X S) : Rows X S
  | 0 => a
  | n+1 => nextRow Tr (evolve Tr a n)

def intended (Tr : Transition S) (h : History X S) (x : X) (t : Time) :=
  Tr (triple (atTime h (t-1)) x)

def trajectory (Tr : Transition S) (h : History X S) :=
  discrete h ∧ ∀ (n : ℕ) x, h x (n+1) = intended Tr h x (n+1)

variable (Tr : Transition S) (a : Config X S)

/-- The row recursion satisfies (2.6) at every real t ≥ 1,
including the entire interval after each integer update. -/
theorem equation (x : X) {t : Time} (ht : 1 ≤ t) :
    hold (evolve Tr a) x t = intended Tr (hold (evolve Tr a)) x t := by
  have h : ⌊t⌋₊ = ⌊t-1⌋₊+1 := by
    rw [← Nat.floor_add_one (zero_le : (0 : Time) ≤ t-1),tsub_add_cancel_of_le ht]
  rw [hold,h,evolve]
  rfl

/-- Definition 2.4's trajectory exists for every initial row
on either the line or any finite periodic lattice. -/
theorem evolve_trajectory : trajectory Tr (hold (evolve Tr a)) :=
  ⟨held_discrete _,fun _ x => equation Tr a x (le_add_self)⟩

/-- The initial configuration and the deterministic transition
determine a unique history, as asserted below (2.6). -/
theorem unique_trajectory :
    ∃! h : History X S, atTime h 0 = a ∧ trajectory Tr h := by
  refine ⟨hold (evolve Tr a),⟨?_,evolve_trajectory Tr a⟩,?_⟩
  · funext x
    simp [atTime,hold,evolve]
  rintro h ⟨start,hd,steps⟩
  have eq : sample h = evolve Tr a := by
    funext n
    induction n with
    | zero => simpa [sample,evolve] using start
    | succ n ih =>
      funext x
      rw [evolve,← ih]
      change h x (↑(n+1 : ℕ)) = _
      rw [Nat.cast_add,Nat.cast_one,steps]
      simp only [intended,add_tsub_cancel_right]
      rfl
  rw [← eq,hold_sample hd]

end
end Gacs.Paper
