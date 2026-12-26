module

public import Gacs.Paper.Uniform.Wire
public import Gacs.Paper.Wide.Gate

/-! Uniform §19.7/11 control word. The low descriptor and both ordered packet copies retain their places. Every work destination gets an independent peer move and old-input instruction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

open Twenty

def putPair : Option (Piece s × Box s) → ℕ
  | none => 0
  | some (i,m) => 1 + 2*(i.val + 2^payloadBits s*m.val)

def putMove : Option (Bool × Box s) → ℕ
  | none => 0
  | some (j,m) => 1 + 2*j.toNat + 4*m.val

def putSource (a : LaneSource s) : ℕ :=
  (match a.1 with | none => 0 | some j => 1 + j.toNat) + 4*a.2.val

def putGate (k : LaneOp s) : ℕ :=
  let pack (a : LaneSource s) (tail : ℕ) := putSource a + 2^moveBits s * tail
  match k with
  | .identity => 0
  | .fill b => 1+b.toNat
  | .copy a => 3+8*putSource a
  | .xor a b => 4+8*pack a (putSource b)
  | .and a b => 5+8*pack a (putSource b)
  | .vote a b c => 6+8*pack a (pack b (putSource c))

def packFields {n : ℕ} (w : ℕ) (f : Fin n → ℕ) :=
  (List.finRange n).foldr (fun i v => f i + 2^w * v) 0

/-- Little-endian scalar order. A clear tag is still issued separately
for a vacancy. All operands denote lanes, never their contents. -/
def encodeOrder (toMail fromMail : Option (Piece s × Box s))
    (peer : Box s → Option (Bool × Box s)) (ops : Box s → LaneOp s) : ℕ :=
  let a := 2^copyBits s
  let m := packFields (moveBits s) (fun i => putMove (s := s) (peer i))
  let k := packFields (3+3*moveBits s) (fun i => putGate (ops i))
  2+4*(putPair (s := s) toMail+a*(putPair (s := s) fromMail+a*
    (m+2^(mailCount s*moveBits s)*k)))

end Gacs.Paper.Uniform.Bus
