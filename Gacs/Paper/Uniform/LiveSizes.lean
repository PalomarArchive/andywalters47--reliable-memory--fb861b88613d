module

public import Gacs.Paper.Uniform.LivePart

/-! I → F. Variable-width scalar bases. Old votes and
the outgoing order have their full command widths. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Sizes
open Twelve Template
noncomputable section

variable (m : ℕ)

def multiple (a b : ℕ) : Form m 3 (fun x => 2^(a + b * Store.digits x.s)) :=
  ((Form.const (2^a)).mul ((Names.shift m).power b)).change
    (by intro x _; rw [pow_add,Nat.mul_comm b,pow_mul])

def bit : Power m 1 (fun _ => Digits.flag) := Form.const 2

def age : Power m 1 (fun x => Store.number x.s) := Names.shift m

def letter : Power m 3 (fun x => (Store.header x.s).optional) :=
  (multiple m 3 3).change (by
    intro x _; congr 1
    simp only [Store.header,Store.number,Digits.optional,Digits.bits,
      Digits.flag,Digits.via,Digits.both]
    omega)

def heard : Power m 3 (fun x => Store.heard x.s) :=
  (multiple m 4 2).change (by
    intro x _; congr 1
    simp only [Store.heard,Store.number,Digits.optional,Digits.bits,
      Digits.flag,Digits.via,Digits.both]
    omega)

def latch : Power m 3 (fun x => Store.latch x.s) :=
  (multiple m 9 4).change (by
    intro x _; congr 1
    simp only [Store.latch,Store.heard,Store.number,Digits.optional,Digits.bits,
      Digits.flag,Digits.via,Digits.both,Digits.pair]
    omega)

def rack : Power m 3 (fun x => Store.rack x.s) :=
  (multiple m 60 60).change (by
    intro x _; congr 1
    simp only [Store.rack,Store.header,Store.number,Digits.optional,Digits.bits,
      Digits.flag,Digits.via,Digits.both,Digits.pair]
    omega)

def courier : Power m 3 (fun x => (Store.header x.s).optional.pair) :=
  (multiple m 6 6).change (by
    intro x _; congr 1
    simp only [Store.header,Store.number,Digits.optional,Digits.bits,
      Digits.flag,Digits.via,Digits.both,Digits.pair]
    omega)

def command : Power m 1 (fun _ => Digits.flag.array 3) := Form.const 8

def order : Power m 6 (fun x => Store.order x.s) := Names.wide m

end
end Gacs.Paper.Uniform.Live.Sizes
