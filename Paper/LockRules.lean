module

public import Paper.Lock
public import Paper.PrintedContest

/-! The locked row under three readings of the rule, and the identity of the
contest used there with the one in the project. -/

@[expose] public section

namespace Gacs.Paper.Race.Lock
open Twelve Thirteen Fourteen
noncomputable section
open scoped Classical

section contest
variable {v : Level}

/-- What the contest sees of a germ cell, relative to its centre. -/
def view (x : Sprout v) : Cell where
  addr := x.addr.val - center v
  lo := (x.ends false).val - center v
  hi := (x.ends true).val - center v
  size := x.size.val
  dom := x.dominant
  dir := x.dir

/-- `less` is the project's `privileged`, for every pair of cells and every
rule whose two largest arms are those of the project. -/
theorem less_iff (r : Rule) (hl : r.L = center v - germEnd v false)
    (ha : r.A = germEnd v true - center v) (j : Bool) (a b : Sprout v) :
    less r j (view a) (view b) ↔ Printed.privileged j a b := by
  have h (j : Bool) (x : Sprout v) : Lock.reached r j (view x) ↔ Printed.reached j x := by
    unfold Lock.reached Printed.reached view
    cases j <;> simp only [hl,ha,ite_true,Bool.false_eq_true,ite_false] <;> omega
  unfold less Printed.privileged Printed.larger
  simp only [h]
  simp only [view]
  constructor <;> (intro k; rcases k with ⟨p,q|q⟩|⟨p,q,⟨t,z⟩|⟨t,z⟩⟩) <;>
    first
    | exact .inl ⟨p,.inl q⟩
    | exact .inl ⟨p,.inr (by omega)⟩
    | exact .inr ⟨p,q,.inl ⟨t,z⟩⟩
    | exact .inr ⟨p,q,.inr ⟨t,by omega⟩⟩

/-- The heart of the matter in the project's own terms: a cell of a home whose
far end is not finished loses to a home whose far end is finished, and the two
random bits do not enter. -/
theorem bits_do_not_matter (j : Bool) (a b : Sprout v) (x y : Bool)
    (h : ¬Printed.reached (!j) a) (k : Printed.reached j b) :
    Printed.privileged j {a with dominant := x} {b with dominant := y} :=
  .inl ⟨h,.inl k⟩
end contest

/-- The full size is `5*q`. The centre is at `q/2`, as in the paper. -/
def leftArm (q : ℕ) : ℤ := (q:ℤ)/2 + 2*q
def rightArm (q : ℕ) : ℤ := 3*(q:ℤ) - 1 - (q:ℤ)/2

/-- The installed rule: a finished side is left alone, and a new cell takes its
maker's record of the far end. -/
def installed (q : ℕ) : Rule where
  L := leftArm q
  A := rightArm q
  side l h := decide (l = leftArm q ∨ (h ≠ rightArm q ∧ h ≤ l))
  bornLo p a := if 0 < a then p.lo else a
  bornHi p a := if a < 0 then p.hi else a

/-- The same before the end record was made to travel. -/
def older (q : ℕ) : Rule :=
  { installed q with bornLo := fun _ a => a, bornHi := fun _ a => a }

/-- The printed choice of side: the shorter arm, and the right one in a tie. A
new cell becomes a sibling of its maker and takes its record. -/
def printed (q : ℕ) : Rule :=
  { installed q with side := fun l h => decide (h ≤ l) }

theorem installed_fits {q s : ℕ} (one : 1 ≤ s) (small : s ≤ q) :
    Fits (installed q) s (5*(q:ℤ) - s) where
  one := one
  left := by change _ ≤ (q:ℤ)/2+2*q; omega
  right := by change _ ≤ 3*(q:ℤ)-1-(q:ℤ)/2; omega
  gap := by change _ = (q:ℤ)/2+2*q+(3*(q:ℤ)-1-(q:ℤ)/2)+1-s; omega
  goRight := decide_eq_true (.inl rfl)
  goLeft := by
    refine decide_eq_false ?_
    rintro (h|h)
    · change leftArm q - _ = leftArm q at h; omega
    · exact h.1 rfl
  keepLo := .inr fun _ _ h => ite_eq_left h
  keepHi := .inr fun _ _ h => ite_eq_left h

theorem older_fits {q : ℕ} (big : 1 ≤ q) : Fits (older q) 1 (5*(q:ℤ) - (1:ℕ)) :=
  let f := installed_fits (q:=q) le_rfl big
  ⟨le_rfl,f.left,f.right,f.gap,f.goRight,f.goLeft,.inl rfl,.inl rfl⟩

theorem printed_fits {q s : ℕ} (even : Even q) (two : 2 ≤ s) (small : s ≤ q) :
    Fits (printed q) s (5*(q:ℤ) - s) := by
  have f := installed_fits (q:=q) (one_le_two.trans two) small
  obtain ⟨k,rfl⟩ := even
  refine ⟨f.one,f.left,f.right,f.gap,?_,?_,f.keepLo,f.keepHi⟩
  · refine decide_eq_true ?_
    change rightArm (k+k) - s ≤ leftArm (k+k)
    unfold rightArm leftArm; push_cast; omega
  · refine decide_eq_false ?_
    change ¬rightArm (k+k) ≤ leftArm (k+k) - s
    unfold rightArm leftArm; push_cast; omega

/-- No choice of random bits, by any strategy, produces a full home. -/
def Locks (r : Rule) (q s : ℕ) : Prop :=
  ∀ bits : ℕ → ℤ → Bool,
    (∃ c : ℕ → Row, Placed r (5*(q:ℤ)-s) 0 (c 0) ∧ ∀ i, Stage r s (bits i) (c i) (c (i+1))) ∧
    ∀ c : ℕ → Row, Placed r (5*(q:ℤ)-s) 0 (c 0) → (∀ i, Stage r s (bits i) (c i) (c (i+1))) →
      ∀ i m, Records r (bits i) (c i) m → ∀ x,
        (m x).size = 5*(q:ℤ) - s ∧ ¬((m x).lo = -r.L ∧ (m x).hi = r.A)

theorem locks {r : Rule} {q s : ℕ} (f : Fits r s (5*(q:ℤ)-s)) : Locks r q s := by
  intro bits
  refine ⟨exists_forever f bits,fun c start runs i m a x => ?_⟩
  have h := (forever f c bits start runs i).2 m a x
  exact ⟨h.1.trans f.gap.symm,h.2⟩

theorem installed_locks {q s : ℕ} (one : 1 ≤ s) (small : s ≤ q) : Locks (installed q) q s :=
  locks (installed_fits one small)
theorem older_locks {q : ℕ} (big : 1 ≤ q) : Locks (older q) q 1 := locks (older_fits big)
theorem printed_locks {q s : ℕ} (even : Even q) (two : 2 ≤ s) (small : s ≤ q) :
    Locks (printed q) q s := locks (printed_fits even two small)

end
end Gacs.Paper.Race.Lock





