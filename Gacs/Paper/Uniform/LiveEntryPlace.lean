module

public import Gacs.Paper.Uniform.LiveEntryDone
public import Gacs.Paper.Uniform.LiveMailProjection

/-! §19.3. Place every old upper drawer into a genuine
lower Util subinterval. The broad bit at a member is independent
of its narrow control bits, its payload stack and its spare banks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable (u : UpperRow s) (spare : Extra s)

def drawer (x : ℤ) (q : Box s.next) : Strong.Word (Fabric.width s.next.next) :=
  (Upper.project s.next (slots Access.fixed s.next) (u x).2).2 (mailAt q)

def baseAt (q : Box s.next) := q.val * Live.span s.next

theorem space (q : Box s.next) : Repair.enough s.next (baseAt q) := by
  have b := (Nat.mul_le_mul_right (Fabric.span s.next) q.isLt).trans (Fabric.mail_fits s.next)
  rw [Nat.succ_mul] at b
  exact b

def addressAt (q : Box s.next) (j : Fin (Fabric.span s.next)) := baseAt q + j.val

def bankData (k : ℤ) : Strong.Word (Fabric.width s.next) :=
  let i := Turn.seat s.next k
  let q := i.toNat / Live.span s.next
  if e : q < mailCount s.next then
    Fabric.read s.next (drawer u (k-i) ⟨q,e⟩)
      ⟨i.toNat % Live.span s.next,Nat.mod_lt _ (spanPos _)⟩
  else fun _ => false

def mailData : Extra s :=
  fun k t => if t.val = s.next.P + low Slot.util then bankData u k else spare k t

def placedData := loaded u (mailData u spare)

variable (q : Box s.next) (j : Fin (Fabric.span s.next))

theorem splitAddr : addressAt q j / Live.span s.next = q.val ∧
    addressAt q j % Live.span s.next = j.val := by
  have b : j.val < Live.span s.next := j.isLt
  unfold addressAt baseAt
  rw [Nat.mul_comm,Nat.mul_add_div (spanPos _),Nat.div_eq_of_lt b,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  exact ⟨rfl,rfl⟩

theorem sample (room : Slot.boxes ≤ mailCount s) (root : Turn.seat s.next x = 0) :
    placedData u spare (x+addressAt q j) (mailAt (lower room (b:=Slot.util) (by decide))) =
      Fabric.read s.next (drawer u x q) j := by
  let l := lower room (b:=Slot.util) (by decide)
  let k := x+addressAt q j
  have base : Turn.seat s.next k = addressAt q j := Seed.position root (subcolumn (space q) j)
  have a : placedData u spare k (mailAt l) = mailData u spare k (mailAt l) :=
    Fin.append_right _ (fun m : Box s => mailData u spare k (mailAt m)) l
  have atLow : (mailAt l).val = s.next.P + low Slot.util := rfl
  erw [a,mailData,ite_eq_left atLow]
  have b : k-addressAt q j = x := by unfold k;omega
  have c : (Turn.seat s.next k).toNat/Live.span s.next < mailCount s.next := by
    rw [base,Int.toNat_natCast,(splitAddr q j).1]
    exact q.isLt
  unfold bankData
  dsimp only
  erw [dite_eq_left c]
  simp only [base,b,Int.toNat_natCast,(splitAddr q j).1]
  exact congrArg (Fabric.read s.next (drawer u x q)) (show
    (⟨addressAt q j % Live.span s.next,Nat.mod_lt _ (spanPos _)⟩ : Fin (Fabric.span s.next)) = j
    from Fin.ext (splitAddr q j).2)


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
