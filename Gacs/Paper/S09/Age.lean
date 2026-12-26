module

public import Gacs.Paper.S09.Charges

/-! Definitions 9.7 and 9.8. Translation of serial composition
and of a repeated body into elementary linear tests on the old
Age field, with one copy of each instruction in the program. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)
variable {q : ℕ}

def localField (J : Segment) : Source :=
  ⟨.center,⟨.literal J.first,.literal J.past⟩⟩

def counter (J : Segment) (s : Word q) := asNat (bits s J.first J.past)

def timed (J : Segment) (t n : ℕ) (I : Instruction) : Instruction :=
  { I with tests := active (t+n) (localField J) (place 0 t (t+n)) ++ I.tests }

def schedule (J : Segment) (t n : ℕ) (P : Rules) : Rules := P.map (timed J t n)

def program (D : Rules) (args : Params) (P : Rules) : Rule (Word q) := pfor P (command D args)

variable (J : Segment) (t n : ℕ) (D : Rules) (args : Params)

/-- Attaching the two linear inequalities conjoins an age
interval to the old tests, without changing their meaning. -/
theorem timed_test (I : Instruction) (r : Triple q) :
    enabled (timed J t n I) r ↔
      (t ≤ counter J r.2.1 ∧ counter J r.2.1 < t+n) ∧ enabled I r := by
  have a := range_test (t+n) (localField J) r (place 0 t (t+n)) I.op I.args
  have e : address (localField J) r = counter J r.2.1 := rfl
  rw [e] at a
  simp only [place,min_self,atPlace,enabled] at a
  simp only [timed,enabled,place,List.forall_mem_append,a]

/-- An age guard on one elementary instruction implements
the paper's single-step version of for n steps of Age. -/
theorem timed_action (I : Instruction) :
    command D args (timed J t n I) = during (counter J) t n (command D args I) (S := Word q) := by
  funext r u
  simp only [command,guard,during,timed_test]
  by_cases h : t ≤ counter J r.2.1 ∧ counter J r.2.1 < t+n
  · simp only [ite_eq_left h,and_iff_right h]
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.1)]

/-- To run the same body at each age in a half-open interval,
emit the guarded instructions only once. Even a My-rules read
gets the full enclosing description D. -/
theorem scheduled_action (P : Rules) : program D args (schedule J t n P) =
    during (counter J) t n (program D args P) (S := Word q) := by
  induction P with
  | nil =>
    funext r u
    simp [program,schedule,pfor,during,guard,skip]
  | cons I P ih =>
    change above (command D args (timed J t n I)) (program D args (schedule J t n P)) =
      during (counter J) t n (above (command D args I) (program D args P)) (S := Word q)
    rw [timed_action,ih]
    funext r u
    simp only [during,guard,above]
    split <;> rfl

/-- Concatenation keeps the earlier instructions at higher
priority and leaves the enclosing rule text unchanged. -/
theorem program_append (P R : Rules) :
    program D args (P++R) = above (program D args P) (program D args R) (S := Word q) := by
  induction P with
  | nil => rfl
  | cons I P ih =>
    change above (command D args I) (program D args (P++R)) =
      above (above (command D args I) (program D args P)) (program D args R) (S := Word q)
    rw [ih,group]

/-- R₁ followed by R₂ uses exactly their two age intervals.
This is the Retrieve then Eval example on p. 85 for arbitrary
elementary bodies and their specified durations. -/
theorem series_text (m : ℕ) (P R : Rules) :
    program D args (schedule J t n P ++ schedule J (t+n) m R) =
      series (counter J) t n m (program D args P) (program D args R) (S := Word q) := by
  rw [program_append,scheduled_action,scheduled_action]
  rfl

/-- A repeat of a fixed body contributes one extra pair of
tests per instruction regardless of its duration. This counts
instructions, not bits. Each endpoint still costs binary digits. -/
theorem schedule_count (P : Rules) :
    (schedule J t n P).length = P.length ∧
    ((schedule J t n P).map (fun I => I.tests.length)).sum =
      (P.map (fun I => I.tests.length)).sum + 2*P.length := by
  refine ⟨List.length_map _,?_⟩
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [schedule,List.map_cons,timed,List.length_append,active,List.length_cons,
      List.length_nil,List.sum_cons] at ih ⊢
    omega

end
end Gacs.Paper.Nine
