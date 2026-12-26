module

public import Gacs.Paper.Frontier.RecoverWritten
public import Gacs.Paper.Uniform.LiveRecoverInput

/-! §19.1 → §19.5. This narrow decoder job executes exactly the installed header reader on arbitrary two-band input, including incorrect or ambiguous symbols. This statement uses logical pulses. The separate physical-age service and literal dispatcher are still required. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

open Live.Parity Live.Parity.Height Live.Recover Live.Recover.Tree
set_option maxRecDepth 3100
variable {s : Level} {r l t : ℕ} {d : Test.Point.Addr} {x : Parity.Trace} {H : ℕ}

def decoder (s : Level) (H l : ℕ) (dst : Test.Point.Addr) : Job :=
  thenJob (decodeTime (checks s) (54*s.P)) (rawJob (54*s.P) (checks s) l)
    (selectJob s.next H dst)

def duration (s : Level) (H : ℕ) := decodeTime (checks s) (54*s.P) + Test.bill H

theorem coordinate (j : Index s r) :
    RS.width (degree s r)*(cell j).1.val + (cell j).2.val = j.val := by
  rw [Nat.add_comm]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)

theorem information (ok : Scale s.plan r) (room : Room s r)
    (p : Plays (carrierWidth s) x t (decodeTime (checks s) (54*s.P))
      (rawJob (54*s.P) (checks s) l)) (source : l < 40)
    (j : Fin (Recover.panel s Access.fixed)) :
    x (t+decodeTime (checks s) (54*s.P)) j.val Test.rawSlot =
      corrected room l (x t) j := by
  let k : Index s r := Fin.castLE room j
  have v : Live.low l < 80 := by unfold Live.low Slot.box;dsimp;omega
  have w : Live.high l < 80 := by unfold Live.high Slot.box;dsimp;omega
  rw [carrierWidth,← Height.width s ok] at p
  have q := lowWord (d:=degree s r) p v w (cell k).1 (cell k).2
  rw [coordinate k] at q
  rw [← Height.width s ok]
  exact q

theorem readerJob (ok : Scale s.plan r) (room : Room s r)
    (p : Plays (carrierWidth s) x t (duration s (Recover.panel s Access.fixed))
      (decoder s (Recover.panel s Access.fixed) l d)) (source : l < 40)
    (j : Fin (Recover.panel s Access.fixed)) :
    x (t+duration s (Recover.panel s Access.fixed)) j.val d.val = normalized room l (x t) j := by
  obtain ⟨first,second⟩ := split_run p
  have inside : Recover.panel s Access.fixed ≤ carrierWidth s := by
    rw [carrierWidth,← Height.width s ok,add_mul]
    exact le_trans room (Nat.le_add_right _ _)
  rw [duration,← Nat.add_assoc]
  exact normalizedAt (ink:=x t) (l:=l) (room:=room)
    (fun z h i e => second z h i (e.trans_le inside)) (information ok room first source) j

end
end Gacs.Paper.Frontier.Ribbon

