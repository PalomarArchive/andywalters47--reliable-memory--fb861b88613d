module

public import Gacs.Paper.Uniform.LiveRoom
public import Gacs.Paper.Uniform.Witness

/-! I → F. The radius, packet ratio, mailbox count and
clock are parameters. Two shifts and an upper scalar
width complete the actual terminal layout. None carries
outcomes, instructions or data from an old neighborhood. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Names
open Twelve Template
noncomputable section

def packets : Num 1 (fun x => x.s.P) := Num.named 5 (fun _ => rfl)
def localShift : Num 1 (fun x => 2^Bus.payloadBits x.bottom) :=
  Num.named 29 (fun _ => rfl)
def upperShift : Num 1 (fun x => 2^Bus.payloadBits x.s) :=
  Num.named 30 (fun _ => rfl)
def reserve : Num 1 (fun x => upperSlots x.s) :=
  Num.named 31 (fun _ => rfl)

def duration : Num 2 (fun x => x.s.plan.R*x.s.next.P*x.s.Q) :=
  (Num.sub growing process).rename (by
    intro x; rw [Level.growing,Nat.add_sub_cancel_left])

def upperPackets : Num 4 (fun x => x.s.next.P) :=
  (Num.div (Num.div duration sizeQ.widen) ratio.widen).rename (by
    intro x
    rw [Nat.mul_div_cancel _ (by have := (stages x.s).1; omega),
      Nat.mul_div_cancel_left _ (Eleven.lengths x.s.plan x.s.n).2.1])

def scale : Num 3 (fun x => x.s.plan.K) :=
  (Num.div compute.widen duration).rename (by
    intro x
    rw [Level.compute,mul_assoc x.s.plan.K,mul_assoc x.s.plan.K,
      Nat.mul_div_cancel]
    have a := (Eleven.lengths x.s.plan x.s.n).2.1
    have b : 0 < x.s.next.P := (Eleven.lengths x.s.plan (x.s.n+1)).2.2.1
    have c : 0 < x.s.Q := by have := (stages x.s).1; omega
    positivity)

def width : Num 5 (fun x => columns x.s) := Num.div sizeQ.widen upperPackets
def length : Num 6 (fun x => span x.s) := Num.mul packets.widen width

theorem priced (s : Level) (fixed : ℕ) :
    Store.reserve s fixed = fixed + Template.overhead s := by
  unfold Store.reserve Template.overhead
  rw [Store.width]
  unfold Store.wide Store.digits Store.address
  change fixed+1+5*_+(217+70*_+3*(Bus.mk (s := s) 0 0 0).orderBits) = _
  omega

theorem exact_reserve (s : Level) (fixed : ℕ)
    (h : Store.reserve s.next fixed ≤ s.Q) :
    fixed + upperSlots s = Store.reserve s.next fixed := by
  rw [priced] at h ⊢
  rw [upperSlots,min_eq_right (by omega)]

end
end Gacs.Paper.Uniform.Live.Names
