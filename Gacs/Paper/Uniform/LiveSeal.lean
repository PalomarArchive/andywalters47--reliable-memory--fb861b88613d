module

public import Gacs.Paper.Uniform.LivePost

/-! VERIFIER #4309. Candidate marker reliability test for the guarded outgoing
age field only. Use the same two-Q range that already permits a nonfinal
reservation in §18.4. No receiver test, new field, retry or acknowledgment. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

def ageBound (s : Level) (x : Face) (z : Stamp) :=
  x.age ≤ z.posted + 2*s.Q ∧ z.posted ≤ x.age + 2*s.Q

def needsAge (f : Field) (land : Bool) (x : Face) :=
  match f,land with
  | .age,false => x.member
  | _,_ => false

def ageSeal (s : Level) (f : Field) (land : Bool) (x : Face) (md : Reading) (a : Letter) : Letter :=
  match md with
  | .literal => a
  | .guarded =>
    if needsAge f land x then
      match a with
      | none => none
      | some z => if x.age ≤ z.posted + 2*s.Q ∧ z.posted ≤ x.age + 2*s.Q then some z else none
    else a


variable {s : Level} {f : Field} {l : Bool} {x : Face} {a : Letter}

theorem ageSeal_none : ageSeal s f l x .guarded none = none := by
  simp [ageSeal]

theorem ageSeal_id (ok : needsAge f l x = true → ∀ z, a = some z → ageBound s x z) :
    ageSeal s f l x .guarded a = a := by
  cases a with
  | none => exact ageSeal_none
  | some z =>
    by_cases on : needsAge f l x = true
    · exact (ite_eq_left on).trans (ite_eq_left (ok on z rfl))
    exact ite_eq_right on

theorem ageSeal_some {z : Stamp} (hit : ageSeal s f l x .guarded a = some z) :
    a = some z ∧ (needsAge f l x = true → ageBound s x z) := by
  by_cases on : needsAge f l x = true
  · simp only [ageSeal,on,↓reduceIte] at hit
    cases a with
    | none => contradiction
    | some y =>
      dsimp only at hit
      split at hit
      · rename_i price
        cases hit
        exact ⟨rfl,fun _ => price⟩
      contradiction
  simp only [ageSeal,on] at hit
  exact ⟨hit,fun h => (on h).elim⟩

end Gacs.Paper.Uniform.Live
