module

public import Gacs.Paper.Frontier.ReadDamaged
public import Gacs.Paper.Uniform.LiveRecoverStripe

/-! §19.5. On the actual scalar installation every word is accepted. The identified header uses the trial decoder even when raw systematic bits disagree. No eight-error correction follows. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Eleven Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height
set_option maxRecDepth 3200

variable {p : Tower} {n r : ℕ}
variable (ok : Scale p.plan r) (room : Room (p.lev n) r)
variable (v : Block (p.floor n).S (p.lev n).Q)

theorem total :
    Nineteen.accepted (wires p n ok room).reader.tracks v := by
  apply (scalar_accepted ok room v).mpr
  exact Recover.automatic (header_room (p.lev n) ok) ((utilPacket p n ok).read v)

theorem content_raw :
    letter (wires p n ok room).reader.tracks v =
      LetterRead.raw (p.lev n) (Solo (p.lev n)) (front room (Nineteen.unpack (utilPacket p n ok) v))
        (WidthZero.empty _) := by
  rw [letter,ite_eq_left (total ok room v)]
  exact pack_eq ok room (Nineteen.unpack (utilPacket p n ok) v)
    (fun i => Nineteen.unpack (payPacket p n ok i) v)

def solved (ok : Scale p.plan r) (v : Block (p.floor n).S (p.lev n).Q) :=
  RS.Wire.decode (t:=4) (n:=checks (p.lev n)) (Recover.single ((utilPacket p n ok).read v))

theorem exactWord :
    Recover.single (Nineteen.unpack (utilPacket p n ok) v) = solved ok v :=
  Recover.bits (header_room (p.lev n) ok) ((utilPacket p n ok).read v)

def solvedHead (ok : Scale p.plan r) (room : Room (p.lev n) r)
    (v : Block (p.floor n).S (p.lev n).Q) : LetterRead.HeadWord (p.lev n) (Solo (p.lev n)) :=
  fun i => let c := cell (Fin.castLE room i); solved ok v c.1 c.2

theorem exactHead :
    front room (Nineteen.unpack (utilPacket p n ok) v) = solvedHead ok room v := by
  funext i
  exact congrFun (congrFun (exactWord ok v) (cell (Fin.castLE room i)).1)
    (cell (Fin.castLE room i)).2

theorem trialResult :
    letter (wires p n ok room).reader.tracks v =
      LetterRead.raw (p.lev n) (Solo (p.lev n)) (solvedHead ok room v)
        (WidthZero.empty _) := by
  rw [content_raw,exactHead]

end
end Gacs.Paper.Frontier.Ribbon

