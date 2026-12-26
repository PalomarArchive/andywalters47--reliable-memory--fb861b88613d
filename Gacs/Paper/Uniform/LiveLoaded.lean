module

public import Gacs.Paper.Uniform.LiveTriples
public import Gacs.Paper.Uniform.LiveLocalPacked

/-! §§19.3,19.8 → §20. Bind the actual upper payload, in order and
without redundancy, to the physical old stack. The complementary
mailboxes remain arbitrary. This is the systematic data projection. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access Seventeen Desk Desk.Wave Frontier Twenty
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {p : Plan} {m : ℕ} (v : Literal p m)
    (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s)
    {x : ℤ}

def fieldAt (x : ℤ) (q : Piece s.next) : Strong.Word (Fabric.width s.next.next) :=
  (Upper.project s.next (slots Access.fixed s.next) (u x).2).2 (payloadAt q)

/-- Each true column holds P consecutive field slices of one
packet. Non-payload slots are still the supplied old mailbox data. -/
def stackAt (s : Level) (k : ℤ) (l : Piece s) :=
  (Turn.seat s.next k).toNat % columns s.next * s.next.P + l.val

def physicalAt (k : ℤ) (l : Piece s) : Strong.Word (Fabric.width s.next) :=
  let i := Turn.seat s.next k
  let q := i.toNat / columns s.next
  if a : q < s.next.next.P then
    if b : stackAt s k l < Fabric.span s.next then
      Fabric.read s.next (fieldAt u (k-i) ⟨q,a⟩) ⟨stackAt s k l,b⟩
    else fun _ => false
  else fun _ => false

def loaded : Extra s := fun k =>
  Fin.append (physicalAt u k) (fun j : Box s => spare k (mailAt j))

theorem loaded_piece (k : ℤ) (l : Piece s) :
    loaded u spare k (payloadAt l) = physicalAt u k l :=
  Fin.append_left (physicalAt u k) (fun j : Box s => spare k (mailAt j)) l

theorem arrayZero (k : ℤ) :
    (seed u paint coins spare).array v k 0 = spare k := by
  change ((slots Access.fixed s).bus s).packets
    (furnish s (rackBits (informationAt u k)) (spare k)) = _
  funext j l
  simp only [Bus.packets,furnish,Bus.join,Fin.append_right,Equiv.symm_apply_apply]

variable (q : Piece s.next) (j : Fin (Fabric.span s.next))

theorem pieceBound : j.val / s.next.P < columns s.next := by
  apply (Nat.div_lt_iff_lt_mul (Eleven.lengths s.next.plan s.next.n).2.2.1).mpr
  rw [Nat.mul_comm]
  exact j.isLt

theorem trueColumn : Wave.inside s.next (sourceColumn s.next q.val j.val) := by
  have t := sideSize q.isLt
  exact ⟨by omega, Int.ofNat_lt.mpr ((Nat.add_lt_add_left (pieceBound j) _).trans_le t)⟩

theorem quot : sourceColumn s.next q.val j.val / columns s.next = q.val := by
  unfold sourceColumn
  rw [Nat.mul_comm,Nat.mul_add_div (columnsPos s.next),Nat.div_eq_of_lt (pieceBound j),
    Nat.add_zero]

theorem rem : sourceColumn s.next q.val j.val % columns s.next = j.val / s.next.P := by
  unfold sourceColumn
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (pieceBound j)]

theorem component (root : Turn.seat s.next x = 0) :
    loaded u spare (x + sourceColumn s.next q.val j.val) (payloadAt (unitAt j.val)) =
      Fabric.read s.next (fieldAt u x q) j := by
  have here := Seed.position root (trueColumn q j)
  have offset : stackAt s (x + sourceColumn s.next q.val j.val) (unitAt j.val) = j.val := by
    rw [stackAt,here,Int.toNat_natCast,rem]
    exact Nat.div_add_mod' j.val s.next.P
  refine (loaded_piece u spare _ _).trans ?_
  change physicalAt u _ _ = _
  simp only [physicalAt,here,add_sub_cancel_right,
    Int.toNat_natCast,quot,dite_eq_left q.isLt]
  rw [dite_eq_left (offset.trans_lt j.isLt)]
  exact congrArg (Fabric.read s.next (fieldAt u x q)) (Fin.ext offset)

def stackPacket (d : Seed s) (x : ℤ) (q : Piece s.next) :=
  Fabric.gather s.next fun j =>
    d.array v (x+sourceColumn s.next q.val j.val) 0 (payloadAt (unitAt j.val))

theorem everyPacket (root : Turn.seat s.next x = 0) :
    stackPacket v (seed u paint coins (loaded u spare)) x q = fieldAt u x q := by
  refine Eq.trans ?_ (Fabric.assemble s.next (fieldAt u x q))
  apply congrArg (Fabric.gather s.next)
  funext j
  rw [arrayZero]
  exact component u spare q j root

end
end Gacs.Paper.Uniform.Live.Systematic
