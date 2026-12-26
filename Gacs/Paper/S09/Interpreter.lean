module

public import Gacs.Paper.S09.Language

/-! Direct execution of rule text, 9.6–9.14. Index zero is
My-rules. Positive indices name parameters in order. We distinguish
this string interpreter from the still required implementation
of Interpr as a cellular computation in Theorem 9.2. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)
variable {q : ℕ}

def parameter (P : Rules) (F : Params) : ℕ → Bits
  | 0 => rules.write P
  | i+1 => F[i]?.getD []

def arg (xs : List Bits) (i : ℕ) := xs[i]?.getD []
def value (xs : List Bits) (i : ℕ) := asNat (arg xs i)
def bitAt (s : Bits) (i : ℕ) := s[i]?.getD false

def vote (a b c : Bool) := (a && b) || (b && c) || (c && a)

/-- §§9.14, 19.3. A frame endpoint names a little-endian
integer in the actual parameter block. Name i corresponds to
Param (i+1). Ordinary literals and old-state indices are unchanged. -/
def resolve (F : Params) : Endpoint → Endpoint
  | .frame i => .literal (asNat (F[i]?.getD []))
  | e => e

def locate (F : Params) (a : Slice) : Slice := ⟨resolve F a.first, resolve F a.past⟩

def operand (F : Params) (v : Source) : Source := ⟨v.side, locate F v.field⟩

/-- §9.9, p.87. Width of a temporary word without high zeroes.
The empty positive part has width zero. The corresponding shift
and indexed slice are implemented in Uniform.WidthLoop. -/
def bitWidth (x : ℕ) := Nat.clog 2 (x+1)

def arithmetic (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => x+y
  | 2 => x-y
  | 3 => x*y
  | 4 => x/y
  | 6 => bitWidth x
  | 7 => 2^bitWidth x
  | 8 => (x.testBit y).toNat
  | _ => x%y

def binding (F : Params) (r : Triple q) (s : List ℕ) : Atom → List ℕ
  | .field a => asNat (source r (operand F a)) :: s
  | .name i => asNat (F[i]?.getD []) :: s
  | .numeral n => n :: s
  | .combine i => arithmetic (s[0]?.getD 0) (s[1]?.getD 0) i :: s.drop 2
  | .choose => (if s[0]?.getD 0 = 0 then s[2]?.getD 0 else s[1]?.getD 0) :: s.drop 3

def localValue (F : Params) (r : Triple q) (ts : List Atom) :=
  ((ts.foldl (binding F r) [])[0]?).getD 0

def calculate (P : Rules) (F : Params) (w : ℕ) (xs : List Bits) (r : Triple q) : Operation → Bits
  | .lets ts => binary (localValue F r ts) w
  | .copy => arg xs 0
  | .literal n => binary n w
  | .param i a => [bitAt (parameter P F i) (value xs 0 - a)]
  | .plus => binary (value xs 0 + value xs 1) w
  | .minus => binary (value xs 0 - value xs 1) w
  | .times => binary (value xs 0 * value xs 1) w
  | .quotient => binary (value xs 0 / value xs 1) w
  | .remainder => binary (value xs 0 % value xs 1) w
  | .majority => List.ofFn fun j : Fin w =>
      vote (bitAt (arg xs 0) j.val) (bitAt (arg xs 1) j.val) (bitAt (arg xs 2) j.val)

def holds (r : Triple q) (a : Inequality) :=
  (a.1.map fun t => t.1 * (asNat (source r t.2) : ℤ)).sum ≤ a.2

def enabled (I : Instruction) (r : Triple q) := ∀ a ∈ I.tests, holds r a

def width (I : Instruction) (r : Triple q) :=
  (span I.target r).past - (span I.target r).first

def rhs (P : Rules) (F : Params) (I : Instruction) (r : Triple q) :=
  calculate P F (width I r) (I.args.map (source r)) r I.op

def command (P : Rules) (F : Params) (I : Instruction) : Rule (Word q) :=
  guard (enabled I) (assign I.target (rhs P F I)) skip

def specialize (F : Params) (I : Instruction) : Instruction :=
  ⟨I.tests.map (fun a => (a.1.map (fun t => (t.1, operand F t.2)),a.2)),
   locate F I.target, I.op, I.args.map (operand F)⟩

/-- Read all endpoint names before use, including those in guards.
My-rules always denotes the original serialized template. -/
def runRules (P : Rules) (F : Params) : Transition (Word q) :=
  perform (pfor (P.map (specialize F)) (command P F))

/-- An inapplicable elementary rule leaves all accumulated
effects of lower priority rules untouched. -/
theorem disabled (P : Rules) (F : Params) (I : Instruction) (r : Triple q) (w : Word q)
    (off : ¬ enabled I r) : command P F I r w = w := by simp [command,guard,off,skip]

/-- When an enabled rule supplies an entire valid field, that
field receives the computed value regardless of earlier writes. -/
theorem enabled_write (P : Rules) (F : Params) (I : Instruction) (r : Triple q) (w : Word q)
    (on : enabled I r) (good : valid I.target r) (size : (rhs P F I r).length = width I r) :
    bits (command P F I r w) (span I.target r).first (span I.target r).past =
      rhs P F I r := by
  simp only [command,guard,ite_eq_left on]
  exact assignment _ _ _ _ good size

/-- The highest priority matching instruction sees exactly
the text of the full program, including its own instructions. -/
theorem leading (I : Instruction) (tail : Rules) (F : Params) (r : Triple q)
    (on : enabled (specialize F I) r) (good : valid (locate F I.target) r)
    (size : (rhs (I::tail) F (specialize F I) r).length = width (specialize F I) r) :
    bits (runRules (I::tail) F r) (span (locate F I.target) r).first
      (span (locate F I.target) r).past = rhs (I::tail) F (specialize F I) r := by
  rw [runRules,List.map_cons,perform,pfor_cons,above]
  exact enabled_write _ _ _ _ _ on good size

def asWord (n : ℕ) (xs : Bits) : Word n := fun i => bitAt xs i.val

def inputsOf (r : Triple q) : Bits :=
  List.ofFn r.1 ++ (List.ofFn r.2.1 ++ List.ofFn r.2.2)

def formInput (P : Rules) (F : Params) (r : Triple q) :=
  text P F ++ inputsOf r

def emit (P : Rules) (F : Params) (w : ℕ) (left middle right : Bits) : Bits :=
  List.ofFn (runRules P F (asWord w left,asWord w middle,asWord w right))

def interpret (s : Bits) : Option Bits := do
  let ((P,F),rest) ← description.parse s
  let w := rest.length / 3
  if rest.length = 3*w then
    let left := rest.take w
    let others := rest.drop w
    some (emit P F w left (others.take w) (others.drop w))
  else none

/-- Packing and unpacking an argument preserves every bit. -/
theorem word_back (w : Word q) : asWord q (List.ofFn w) = w := by
  funext i
  simp [asWord,bitAt,i.isLt]

/-- The parser and rule evaluator execute the actual encoded P
on every supplied neighborhood, including a P that reads
My-rules. This identity alone gives no cellular running time. -/
theorem interpret_text (P : Rules) (F : Params) (r : Triple q) :
    interpret (formInput P F r) = some (List.ofFn (runRules P F r)) := by
  have e : (inputsOf r).length = 3*q := by
    simp only [inputsOf,List.length_append,List.length_ofFn]
    omega
  have w : 3*q / 3 = q := by omega
  simp [interpret,formInput,parse_text,e,w]
  simp [inputsOf,emit,word_back]
  rw [← List.drop_drop]
  simp [word_back,-List.drop_drop]

end
end Gacs.Paper.Nine
