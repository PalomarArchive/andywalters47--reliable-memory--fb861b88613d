module

public import Gacs.Paper.S09.Script

/-! The part of Definition 9.6 used for elementary comparisons,
assignment, unsigned arithmetic and parameter access in 9.14.
These are semantics and actual source strings. A time bound for
implementing them on the Work track remains a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)

variable {A B : Type}

def variant (c : Script A) (d : Script B) : Script (A ⊕ B) where
  write
    | .inl x => false :: c.write x
    | .inr y => true :: d.write y
  parse
    | [] => none
    | false::xs => (c.parse xs).map fun t => (Sum.inl t.1,t.2)
    | true::xs => (d.parse xs).map fun t => (Sum.inr t.1,t.2)
  correct v r := by cases v <;> simp [c.correct,d.correct]

def direction : Script Direction := usingScript (pair bit bit)
  (fun
    | .left => (false,false)
    | .center => (false,true)
    | .right => (true,false))
  (fun v => if v.1 then .right else if v.2 then .center else .left)
  (by intro v; cases v <;> rfl)

def segment : Script Segment := usingScript (pair number number)
  (fun f => (f.first,f.past)) (fun t => ⟨t.1,t.2⟩) (by intro; rfl)

def endpoint : Script Endpoint := usingScript
  (variant number (variant (pair direction segment) number))
  (fun
    | .literal i => .inl i
    | .indirect j f => .inr (.inl (j,f))
    | .frame i => .inr (.inr i))
  (fun
    | .inl i => .literal i
    | .inr (.inl p) => .indirect p.1 p.2
    | .inr (.inr i) => .frame i)
  (by intro v; cases v <;> rfl)

def slice : Script Slice := usingScript (pair endpoint endpoint)
  (fun f => (f.first,f.past)) (fun p => ⟨p.1,p.2⟩) (by intro; rfl)

def fieldArg : Script Source := usingScript (pair direction slice)
  (fun a => (a.side,a.field)) (fun t => ⟨t.1,t.2⟩) (by intro; rfl)

abbrev Inequality := List (ℤ × Source) × ℤ

def inequality : Script Inequality := pair (many (pair integer fieldArg)) integer

/-- §§9.6 and 9.9. A finite list of local lets in postfix order.
A field expression always reads the original triple. A name is
a zero-based directory entry. An arithmetic step consumes two
temporaries and a selection consumes three. -/
inductive Atom
  | field (s : Source)
  | name (i : ℕ)
  | numeral (n : ℕ)
  | combine (i : ℕ)
  | choose
  deriving DecidableEq

def atom : Script Atom := usingScript
  (variant fieldArg (variant number (variant number (variant number bit))))
  (fun
    | .field s => .inl s
    | .name i => .inr (.inl i)
    | .numeral n => .inr (.inr (.inl n))
    | .combine i => .inr (.inr (.inr (.inl i)))
    | .choose => .inr (.inr (.inr (.inr false))))
  (fun
    | .inl s => .field s
    | .inr (.inl i) => .name i
    | .inr (.inr (.inl n)) => .numeral n
    | .inr (.inr (.inr (.inl i))) => .combine i
    | .inr (.inr (.inr (.inr _))) => .choose)
  (by intro x; cases x <;> rfl)

inductive Operation
  | copy | plus | minus | times | quotient | remainder | majority
  | literal (n : ℕ)
  | param (i a : ℕ)
  | lets (ts : List Atom)
  deriving DecidableEq

def builtin : Operation → ℕ ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ List Atom))
  | .copy => .inl 0
  | .plus => .inl 1
  | .minus => .inl 2
  | .times => .inl 3
  | .quotient => .inl 4
  | .remainder => .inl 5
  | .majority => .inl 6
  | .literal n => .inr (.inl n)
  | .param i a => .inr (.inr (.inl (i,a)))
  | .lets ts => .inr (.inr (.inr ts))

def readBuiltin : ℕ ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ List Atom)) → Operation
  | .inl 0 => .copy
  | .inl 1 => .plus
  | .inl 2 => .minus
  | .inl 3 => .times
  | .inl 4 => .quotient
  | .inl 5 => .remainder
  | .inl _ => .majority
  | .inr (.inl n) => .literal n
  | .inr (.inr (.inl p)) => .param p.1 p.2
  | .inr (.inr (.inr ts)) => .lets ts

def operation : Script Operation :=
  usingScript (variant number (variant number (variant (pair number number) (many atom)))) builtin readBuiltin
    (by intro v; cases v <;> rfl)

structure Instruction where
  tests : List Inequality
  target : Slice
  op : Operation
  args : List Source
  deriving DecidableEq

def instruction : Script Instruction :=
  usingScript (pair (many inequality) (pair slice (pair operation (many fieldArg))))
    (fun a => (a.tests,a.target,a.op,a.args))
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) (by intro; rfl)

abbrev Rules := List Instruction
abbrev Params := List Bits

def rules : Script Rules := many instruction
def parameters : Script Params := many (many bit)
def description : Script (Rules × Params) := pair rules parameters

def text (P : Rules) (args : Params) := description.write (P,args)

/-- The rule text is independent of the values placed in its
named parameters. Each value is included once in the description. -/
theorem text_length (P : Rules) (args : Params) :
    (text P args).length = (rules.write P).length + (parameters.write args).length :=
  List.length_append

/-- Every rule occurrence contributes its full binary length.
Parallel expansions stored as separate instructions are counted
separately, including all guard and argument bits. -/
theorem rules_length (P : Rules) :
    (rules.write P).length =
      (P.map (fun a => (instruction.write a).length)).sum + P.length + 1 := many_size _ _

/-- The raw parser separates rules and parameters, recovering
the entire following input without alteration. -/
theorem parse_text (P : Rules) (args : Params) (tail : Bits) :
    description.parse (text P args ++ tail) = some ((P,args),tail) :=
  description.correct _ _

end
end Gacs.Paper.Nine
