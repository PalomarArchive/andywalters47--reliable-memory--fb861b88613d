module

public import Gacs.Paper.S09.Age

/-! Expanding the branching shorthands in Definitions 9.6 and
9.8. All complements of binary integer comparisons here have
integer coefficients and use the same fields as the tests. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)
variable {q : ℕ}

def opposite (a : Inequality) : Inequality :=
  (a.1.map (fun p => (-p.1,p.2)), -a.2-1)

def requireTest (a : Inequality) (I : Instruction) := { I with tests := a :: I.tests }
def under (a : Inequality) (P : Rules) := P.map (requireTest a)

def conditional (a : Inequality) (P R : Rules) := under a P ++ under (opposite a) R

def tests (cs : List Inequality) (P R : Rules) :=
  cs.foldr (fun a body => conditional a body R) P

def allHold (cs : List Inequality) (r : Triple q) := ∀ a ∈ cs, holds r a

def alternatives {I : Type} (xs : List I) (C : I → List Inequality) (A : I → Rules)
    (otherwise : Rules) := xs.foldr (fun i rest => tests (C i) (A i) rest) otherwise

/-- The opposite of an elementary linear test can be expressed
as another test in exactly the same language. -/
theorem opposite_iff (a : Inequality) (r : Triple q) :
    holds r (opposite a) ↔ ¬holds r a := by
  have h (xs : List (ℤ × Source)) :
      ((xs.map fun p => (-p.1,p.2)).map
        fun t => t.1 * (asNat (source r t.2) : ℤ)).sum =
        - (xs.map fun t => t.1 * (asNat (source r t.2) : ℤ)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,neg_mul,ih]; omega
  simp only [holds,opposite,h]
  omega

variable (D : Rules) (F : Params)

/-- Adding a test to every elementary instruction is equivalent
to guarding the whole program, with the same enclosing text. -/
theorem guarded_program (a : Inequality) (P : Rules) :
    program D F (under a P) = guard (fun r => holds r a) (program D F P) skip
      (S := Word q) := by
  induction P with
  | nil =>
    funext r u
    simp [program,under,pfor,guard,skip]
  | cons I P ih =>
    change above (command D F (requireTest a I)) (program D F (under a P)) =
      guard (fun r => holds r a) (above (command D F I) (program D F P)) skip (S := Word q)
    rw [ih]
    funext r u
    have e : enabled (requireTest a I) r ↔ holds r a ∧ enabled I r := by
      simp [enabled,requireTest]
    by_cases h : holds r a
    · simp only [command,guard,above,e,h,true_and,ite_true]
      rfl
    · simp only [command,guard,above,e,h,false_and,ite_false,skip]

/-- Combining both guarded programs implements if and else
without evaluating a guard against a partially written record. -/
theorem conditional_program (a : Inequality) (P R : Rules) :
    program D F (conditional a P R) =
      guard (fun r => holds r a) (program D F P) (program D F R) (S := Word q) := by
  rw [conditional,program_append,guarded_program,guarded_program]
  funext r u
  by_cases h : holds r a <;> simp [guard,above,opposite_iff,h,skip]

/-- A conjunction of tests uses the then-body exactly when
each condition holds. -/
theorem tests_program (cs : List Inequality) (P R : Rules) :
    program D F (tests cs P R) =
      guard (allHold cs) (program D F P) (program D F R) (S := Word q) := by
  induction cs with
  | nil =>
    funext r u
    simp [tests,allHold,guard]
  | cons a cs ih =>
    change program D F (conditional a (tests cs P R) R) =
      guard (allHold (a::cs)) (program D F P) (program D F R) (S := Word q)
    rw [conditional_program,ih]
    funext r u
    have e : allHold (a::cs) r ↔ holds r a ∧ allHold cs r := by simp [allHold]
    by_cases h : holds r a <;> simp [guard,e,h]

/-- The complete cfor or cond list compiles into elementary
instructions and executes the first applicable branch only. -/
theorem alternatives_program {I : Type} (xs : List I) (C : I → List Inequality)
    (A : I → Rules) (R : Rules) :
    program D F (alternatives xs C A R) =
      cfor xs (fun i => allHold (C i)) (fun i => program D F (A i))
        (program D F R) (S := Word q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change program D F (tests (C x) (A x) (alternatives xs C A R)) = _
    rw [tests_program,ih]
    rfl

/-- Expansion duplicates the else-body once per guard.
All these copies count toward the length of the actual rule text. -/
theorem tests_count (cs : List Inequality) (P R : Rules) :
    (tests cs P R).length = P.length + cs.length*R.length := by
  induction cs with
  | nil => simp [tests]
  | cons a cs ih =>
    change (conditional a (tests cs P R) R).length = _
    simp only [conditional,under,List.length_append,List.length_map,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end
end Gacs.Paper.Nine
