module

public import Gacs.Paper.Uniform.LiveAlgebra

/-! I → F. Binary shifts for the variable-width registers from
the actual parameter cells. The auxiliary part of a packet is
never read through these expressions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

namespace Names
variable (m : ℕ)

def payload : Form m 1 (fun x => 2^Bus.payloadBits x.bottom) := Form.use localShift
def future : Form m 1 (fun x => 2^Bus.payloadBits x.s) := Form.use upperShift
def members : Form m 1 (fun x => x.s.P) := Form.use packets
def address : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
def shift : Form m 1 (fun x => 2^Store.digits x.s) := Form.use (Num.named 19 (fun _ => rfl))

def header (fixed : ℕ) : Form m 2 (fun x => Store.reserve x.s.next fixed) :=
  ((Form.const fixed).add (Form.use (f := fun x => upperSlots x.s) reserve)).change
    (by intro x h; rw [priced,upperSlots,min_eq_right h.2.1])

def body : Form m 1 (fun x => Frontier.Binary.width x.s.next) :=
  (Form.use (f := fun x => min x.s.Q (Frontier.Binary.width x.s.next))
    (Num.named 23 (fun _ => rfl))).change (by intro x h; exact min_eq_right h.2.2.1)

def order : Form m 1 (fun x => Store.wide x.s) :=
  (Form.use (f := fun x => min x.s.Q (Store.wide x.s))
    (Num.named 32 (fun _ => rfl))).change (by intro x h; exact min_eq_right h.2.2.2)

def variablePart : Form m 1 (fun x => 2^Bus.mailboxBits x.bottom) :=
  (Form.const (2^Nat.clog 2 m)).change
    (by intro x h; unfold Bus.mailboxBits; rw [h.1])

def copy : Form m 3 (fun x => 2^Bus.copyBits x.bottom) :=
  (((Form.const 2).mul (payload m)).mul (variablePart m).widen).change
    (by intro x _; rw [Bus.copyBits,pow_add,pow_add,pow_one])

def nextCopy : Form m 3 (fun x => 2^Bus.copyBits x.s) :=
  (((Form.const 2).mul (future m)).mul (variablePart m).widen).change
    (by intro x _; rw [Bus.copyBits,pow_add,pow_add,pow_one]; rfl)

def move : Form m 1 (fun x => 2^Bus.moveBits x.bottom) :=
  (Form.const (2^(2+Nat.clog 2 m))).change
    (by intro x h; unfold Bus.moveBits Bus.mailboxBits; rw [h.1])

def gate : Form m 1 (fun x => 2^Bus.gateBits x.bottom) :=
  (Form.const (2^(3 + 3*(2 + Nat.clog 2 m)))).change
    (by intro x h; unfold Bus.gateBits Bus.moveBits Bus.mailboxBits; rw [h.1])

def factor := 2+Nat.clog 2 m
def bodyBits := m * (factor m + (3 + 3*factor m))

def wide : Form m 6 (fun x => 2^Store.wide x.s) :=
  (Form.mul ((Form.const 4).mul ((nextCopy m).power 2))
    (Form.const (2^bodyBits m))).change (by
      intro x h
      unfold Store.wide Bus.orderBits
      rw [pow_add,pow_add,Nat.mul_comm 2 (Bus.copyBits _),pow_mul]
      have k : Twenty.mailCount x.s = m := h.1
      unfold Bus.gateBits Bus.moveBits Bus.mailboxBits
      rw [k]
      rfl)

def long : Form m 9 (fun x => 2^Store.size x.s) :=
  (Form.mul ((Form.const (2^217)).mul ((shift m).power 70).widen)
    ((wide m).power 3).widen).change (by
      intro x _
      rw [Store.width,pow_add,pow_add,Nat.mul_comm 70,Nat.mul_comm 3,pow_mul,pow_mul])

end Names
end
end Gacs.Paper.Uniform.Live
