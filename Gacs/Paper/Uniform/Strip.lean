module

public import Gacs.Paper.S09.Interpret

/-! J → I → Twenty.Strip.read. Corollary 8.11 on the actual guarded
§9.1 work interval. Endpoints are fixed walls. A site may be omitted
from any set of updates, and nothing is assumed outside the strip. -/

@[expose] public section

namespace Gacs.Paper.Uniform

open Nine Eight
open scoped Classical
noncomputable section

variable {M : Computer} {p : Bits} {s : ℕ} {k : ℕ} {x y : ℤ}

def inner (s : ℕ) (x : ℤ) := 0 < x ∧ x < s
def closed (s : ℕ) (x : ℤ) := 0 ≤ x ∧ x ≤ s

/-- An arbitrary simultaneous subset of updates of the standard
commutative computer on the initialized work interval. -/
structure Run (M : Computer) (p : Bits) (s : ℕ) (η : Rows ℤ (Full M.work)) : Prop where
  reset : ∀ x, closed s x → η 0 x = setup (bigger M.work) (letters p) s x
  step : ∀ k x, closed s x → η (k+1) x = η k x ∨
    η (k+1) x = nextRow (marching M) (η k) x

variable {η : Rows ℤ (Full M.work)}

theorem inside (i : inner s x) : closed s x := ⟨i.1.le,i.2.le⟩

theorem adjacent (i : inner s x) (l : linked x y) : closed s y := by
  unfold inner at i
  unfold closed
  rcases l with rfl|rfl <;> omega

namespace Run
variable (z : Run M p s η)
include z

/-- The guard required by 3.5 keeps each endpoint fixed even when
the old strip exterior changes in an arbitrary way. -/
theorem walls (a : closed s x) (e : ¬inner s x) (k : ℕ) : η k x = wall _ := by
  induction k with
  | zero => rw [z.reset x a,setup,ite_eq_right (show ¬(0 < x ∧ x < s) from e)]
  | succ k ih =>
    rcases z.step k x a with h|h
    · exact h.trans ih
    rw [h,nextRow,triple,ih]
    exact (computer M).standard.delimiter _ _ _ (fun _ => rfl)

/-- Every actual change of an interior site implements the guarded
Cur/Prev/Age advance. A clock tick is always observable. -/
theorem change (i : inner s x) (d : η (k+1) x ≠ η k x) :
    may (η k (x-1)) (η k x) (η k (x+1)) ∧
    η (k+1) x = combined (action M (η k (x-1)) (η k x) (η k (x+1))) := by
  have e := (z.step k x (inside i)).resolve_left d
  have g := (may_iff M (η k) x).mp (ne_of_eq_of_ne e.symm d)
  exact ⟨g,e.trans (ite_eq_left g)⟩

end Run

def model (M : Computer) (p : Bits) (s : ℕ) (x : ℤ) (a : ℕ) :=
  record M.Tr 3 (setup M.work (letters p) s) (fun _ => .zero) x a

structure Accurate (M : Computer) (p : Bits) (s : ℕ) (η : Rows ℤ (Full M.work)) (k : ℕ) : Prop where
  slope : ∀ x y, inner s x → inner s y → linked x y → ages η k x ≤ ages η k y + 1
  data : ∀ x, inner s x → working (η k x) ∧ fields (η k x) = model M p s x (ages η k x)

/-- A binary input and its star padding contain no interior wall. -/
theorem starts (z : Run M p s η) : Accurate M p s η 0 := by
  refine ⟨fun x y _ _ _ => Nat.zero_le _,fun x i => ?_⟩
  rw [z.reset x (inside i)]
  change working _ ∧ fields _ = model M p s x 0
  unfold model record
  simp only [setup,ite_eq_left (show 0 < x ∧ x < s from i),evolve,ite_true,Nat.cast_zero]
  generalize h : (letters p)[(x-1).toNat]?.getD .star = a
  have good : a ≠ .delimiter := by
    rw [← h,letters,List.getElem?_map]
    cases p[(x-1).toNat]? with
    | none => decide
    | some v => cases v <;> decide
  constructor
  · rw [working,(interior ..).1,(interior ..).2]
    exact ⟨good,by decide⟩
  · rw [fields,(interior ..).1,(interior ..).2]
    congr 2
    funext j
    simp [previous,initialized]
    omega

namespace Accurate
variable (a : Accurate M p s η k)
include a

/-- At an interior face the guard on the three-letter clock is
equivalent to the comparison of actual numbers of updates. -/
theorem ready (i : inner s x) (j : inner s y) (l : linked x y) :
    waitsFor (η k x) (η k y) ↔ ages η k x ≤ ages η k y := by
  rw [waitsFor,imp_iff_right (a.data y j).1, (a.data x i).2,(a.data y j).2]
  exact relative (by decide : 2 < 3) (a.slope _ _ i j l) (a.slope _ _ j i (linked_symm l))

/-- An enabled read uses Cur on ties, Prev after a neighbor's
advance, and the fixed wall at either endpoint. -/
theorem read (z : Run M p s η) (i : inner s x) (l : linked x y)
    (w : waitsFor (η k x) (η k y)) :
    sees (η k x) (η k y) = evolve M.Tr (setup M.work (letters p) s) (ages η k x) y := by
  by_cases j : inner s y
  · rw [sees,ite_eq_left (a.data y j).1,(a.data x i).2,(a.data y j).2]
    exact correct_view _ _ _ _ (by decide : 2 < 3) _ _ ((a.ready i j l).mp w)
      (a.slope _ _ j i (linked_symm l))
  have e : setup M.work (letters p) s y = wall _ := by rw [setup,ite_eq_right (show ¬(0 < y ∧ y < s) from j)]
  rw [z.walls (adjacent i l) j k,wall_fixed M _ _ e, sees,
    ite_eq_right (by exact fun h => h.1 rfl)]
  rfl

/-- A local advance records exactly the next synchronous value. -/
theorem next (z : Run M p s η) (i : inner s x) (d : η (k+1) x ≠ η k x) :
    working (η (k+1) x) ∧ fields (η (k+1) x) = model M p s x (ages η k x+1) := by
  obtain ⟨m,e⟩ := z.change i d
  rw [e,combined_fields]
  refine ⟨still_working M m.1,?_⟩
  have c := congrArg Cur (a.data x i).2
  change current (η k x) = _ at c
  rw [action,a.read z i (.inl rfl) m.2.1,a.read z i (.inr rfl) m.2.2,
      c,(a.data x i).2]
  simp only [model,record,Cur,Age,evolve,nextRow,triple,Nat.cast_succ,
    Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

end Accurate

/-- For every prefix of a local update history, including a
starved one, the entire interior is correct at its local dates. -/
theorem Run.accurate (z : Run M p s η) (k : ℕ) : Accurate M p s η k := by
  induction k with
  | zero => exact starts z
  | succ k ih =>
    constructor
    · intro x y i j l
      have m := age_step η k y
      by_cases eq : η (k+1) x = η k x
      · rw [ages,effective_step,ite_eq_left eq]
        exact (ih.slope _ _ i j l).trans (Nat.succ_le_succ m)
      have h := (z.change i eq).1
      have w : waitsFor (η k x) (η k y) := by
        rcases l with rfl|rfl
        · exact h.2.1
        · exact h.2.2
      rw [ages,effective_step,ite_eq_right eq]
      exact Nat.succ_le_succ (((ih.ready i j l).mp w).trans m)
    · intro x i
      rw [ages,effective_step]
      split
      · rename_i e
        rw [e]
        exact ih.data x i
      · rename_i e
        exact ih.next z i e

end
end Gacs.Paper.Uniform
