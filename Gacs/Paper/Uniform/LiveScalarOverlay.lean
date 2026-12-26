module

public import Gacs.Paper.Uniform.LiveScalarEntry

/-! §19.7. The real parity program reaches Process with the expected payload-independent scalar response on every used address and exactly one held Rand contribution. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun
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
    (i : Draw.Strip s) :
    (Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next) (false,a) i ^^
      (if i.val = Desk.stem Access.fixed s.next then b else false)) =
      Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next) (b,a) i := by
  exact plus (Fin.append (Frontier.Binary.code a.1)
    (((slots Access.fixed s.next).bus s.next).utilityOfAux a.2)) b i


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

theorem overlay (j : Draw.Strip s) :
    Draw.readyBit (d.memo v x (entry s.next j.val) j.val).narrow = Draw.expected v d x y j := by
  rw [Draw.readyBit,hold h md reads setup cap ok codec,sample h reads codec md setup cap ok]
  exact insert _ (Table.output (machine v) (task y)) j


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

