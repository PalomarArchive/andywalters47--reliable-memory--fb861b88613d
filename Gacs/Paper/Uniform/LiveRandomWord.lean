module

public import Gacs.Paper.Uniform.LiveRandomSend
public import Gacs.Paper.Uniform.LiveFirstHold

/-! §19.7. The two stored operands of the upcoming overlay
already combine to exactly the narrow upper response. The
overlay contributes only to Rand, not to any control bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Draw
variable {root : Turn.seat s.next x = 0}


abbrev Strip (s : Level) := Fin (Desk.stem Access.fixed s.next+1)

def coin (p : Plan) (d : Seed s) (x : ℤ) := d.coins (first p s.next) x

def expected (v : Literal p m) (d : Seed s) (x : ℤ) (y : Wave.Triple s) :=
  Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
    (coin p d x,Table.output (machine v) (task y))

def readyBit (n : Thread) := n 8 ^^ n randOut

private theorem plus {n : ℕ} (a : Fin n → Bool) (b : Bool) (i : Fin (n+1)) :
    (Fin.append a (fun _ : Fin 1 => false) i ^^ (if i.val = n then b else false)) =
      Fin.append a (fun _ : Fin 1 => b) i := by
  refine Fin.addCases (m:=n) (n:=1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,Fin.append_left,ite_eq_right (show (Fin.castAdd 1 j).val ≠ n from j.isLt.ne)]
    simp
  rw [Fin.append_right,Fin.append_right]
  fin_cases j
  simp

private theorem insert (b : Bool) (a : Upper.Output s.next (slots Access.fixed s.next))
    (i : Strip s) :
    (Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next) (false,a) i ^^
      (if i.val = Desk.stem Access.fixed s.next then b else false)) =
      Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next) (b,a) i := by
  exact plus (Fin.append (Frontier.Binary.code a.1)
    (((slots Access.fixed s.next).bus s.next).utilityOfAux a.2)) b i

theorem overlayInput (h : Colonies v d) (codec : p.codec = wires) (mode : p.mode = .guarded)
    (reads : TwoReads v d root y) (j : Strip s) :
    readyBit (d.memo v x (entry s.next j.val) j.val).narrow = expected v d x y j := by
  have room : (task y).trailer < (task y).q := by have := narrow_room (task y);omega
  have valid : j.val ≤ (task y).trailer := Nat.le_of_lt_succ j.isLt
  have fit := valid.trans_lt (room.trans reads.cost.narrow)
  have a : Wave.inside s.next j.val := ⟨by omega,Int.ofNat_lt.mpr fit⟩
  have vote := congrFun (wholeHeader h codec mode reads) j
  have bit := congrArg Prod.snd (remains h codec reads.cost root a
     (lasts (funded reads.cost) _).le le_rfl)
  change (d.memo v x (entry s.next j.val) j.val).narrow randOut =
    if (j.val:ℤ).toNat = Desk.stem Access.fixed s.next then coin p d x else false at bit
  rw [Int.toNat_natCast] at bit
  unfold readyBit
  rw [bit]
  exact (congrArg (fun v => v ^^ (if j.val = Desk.stem Access.fixed s.next then
    coin p d x else false)) vote).trans (insert _ (Table.output (machine v) (task y)) j)

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
