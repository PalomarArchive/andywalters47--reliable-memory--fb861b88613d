module

public import Gacs.Paper.Frontier.RecoverPair
public import Gacs.Paper.Uniform.LiveRecoverPass

/-! §19.5 Legalize. A bounded test and one raw kind test determine the entire rewrite. The two default control templates are independent of input data. Even an invalid Record can keep its Rand and utility. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

open Live.Recover.Test
set_option maxRecDepth 2800
variable (s : Level) (a : Upper.Sizes) (w : LetterRead.HeadWord s a)
def bitLine {n : ℕ} (w : Word n) : Line := fun k => Upper.readBit w k

theorem firstPart : extract (bitLine w) 0 (Binary.width s.next) = LetterRead.ctl s a w := by
  funext j
  unfold extract bitLine Upper.readBit LetterRead.ctl
  rw [zero_add,dite_eq_left (by omega)]
  rfl

def flags : Bool × Bool :=
  (Gate.apply (bitLine w) (valid s.next), Gate.apply (bitLine w) vacant)

theorem validHeader : (flags s a w).1 = true ↔ ∃ z, Binary.code z = LetterRead.ctl s a w := by
  exact (pass s.next (bitLine w)).trans (by rw [firstPart s a w])

theorem vacancyFlag (z : Control.D s.next) (h : Binary.code z = LetterRead.ctl s a w) :
    (flags s a w).2 = true ↔ z.kind = .vac :=
  vacancy (w:=bitLine w) (z:=z) (h.trans (firstPart s a w).symm)

def rewriteHead (u : Bool × Bool) : LetterRead.HeadWord s a :=
  let r := LetterRead.draw s a w
  let copy := u.1 && !u.2
  let erase := u.1 && u.2 && !r
  let control := if copy then LetterRead.ctl s a w
    else if erase then Binary.code (Control.blankData s.next)
    else Binary.code (LetterRead.fallback s.next).val
  Fin.append (Fin.append control (if erase then (fun _ => false) else LetterRead.util s a w))
    (fun _ : Fin 1 => r)

theorem actualView (d : Control.D s.next) (b : Bool)
    (m : Word a.utility) (p : Twenty.Packets s a.packet) :
    Desk.narrow (s:=s) (a:=a) (b,d,(a.bus s).join m p) =
      Fin.append (Fin.append (Binary.code d) m) (fun _ : Fin 1 => b) := by
  simp only [Desk.narrow]
  erw [WidthZero.leftPart (a.bus s) m p]

theorem issuedHeader (p : Twenty.Packets s a.packet) :
    rewriteHead s a w (flags s a w) = Desk.narrow (s:=s) (a:=a) (interpret s a w p) := by
  by_cases valid : ∃ z, Binary.code z = LetterRead.ctl s a w
  · obtain ⟨z,h⟩ := valid
    have f := (validHeader s a w).mpr ⟨z,h⟩
    have e : parsed s a w = z := by
      rw [parsed,(Recover.Parse.characterizes _ z).mpr h]
      rfl
    rw [interpret,e,rewriteHead]
    by_cases z0 : z.kind = .vac
    · rw [ite_eq_left z0]
      have g := (vacancyFlag s a w z h).mpr z0
      simp only [f,g]
      cases LetterRead.draw s a w
      · rfl
      exact (actualView _ _ _ _ _ p).symm
    · have g := Bool.eq_false_iff.mpr (mt (vacancyFlag s a w z h).mp z0)
      simp only [ite_eq_right z0,f,g,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.false_and,Bool.false_eq_true,ite_false,ite_true,← h]
      exact (actualView _ _ _ _ _ p).symm
  · have e := Bool.eq_false_iff.mpr (mt (validHeader s a w).mp valid)
    rw [malformed _ _ _ valid p,rewriteHead]
    simp only [e,Bool.false_and,Bool.false_eq_true,ite_false]
    exact (actualView _ _ _ _ _ p).symm

end
end Gacs.Paper.Frontier.Ribbon

