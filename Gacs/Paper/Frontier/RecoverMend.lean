module

public import Gacs.Paper.Frontier.RecoverChoice
public import Gacs.Paper.Uniform.LiveRecoverMend

/-! §19.5. At every pitch the clocked selector yields the exact issued bit of the installed decoder. A malformed header still donates its actual random bit and utility. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

open Live.Recover.Test Live.Parity
set_option maxRecDepth 2700
variable {s : Level} {a : Upper.Sizes} {r l : ℕ}

def blankAt (q : Level) := bitLine (Binary.code (Control.blankData q))
def idleAt (q : Level) := bitLine (Binary.code (LetterRead.fallback q).val)

theorem onPitch {n : ℕ} (z : Word n) (i : Fin n) : bitLine z i.val = z i := by
  rw [bitLine,Upper.readBit,dite_eq_left i.isLt]

theorem overPitch {n : ℕ} (z : Word n) (i : ℕ) (e : n ≤ i) : bitLine z i = false := by
  rw [bitLine,Upper.readBit,dite_eq_right (by omega)]

theorem actualPatch (w : LetterRead.HeadWord s a) (u : Bool × Bool)
    (j : Fin (Binary.width s.next+a.utility+1)) :
    Point.mix (decide (j.val < Binary.width s.next))
      (blankAt s.next j.val) (idleAt s.next j.val)
      u.1 u.2 (!(LetterRead.draw s a w)) (w j) = rewriteHead s a w u j := by
  unfold rewriteHead Point.mix
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      simp only [blankAt,idleAt,Fin.val_castAdd,decide_eq_true k.isLt,ite_true,
        onPitch]
      split_ifs <;> rfl
    · rw [Fin.append_right]
      have out : Binary.width s.next ≤ Binary.width s.next+k.val := by omega
      simp only [blankAt,Fin.val_castAdd,Fin.val_natAdd,decide_eq_false (not_lt.mpr out),
        Bool.false_eq_true,ite_false,overPitch _ _ out]
      split_ifs <;> first | rfl | simp_all
  rw [Fin.append_right]
  have z : i = 0 := Fin.eq_zero _
  subst i
  have out : Binary.width s.next ≤ Binary.width s.next+a.utility+(0 : Fin 1).val := by omega
  simp only [blankAt,Fin.val_natAdd,decide_eq_false (not_lt.mpr out),Bool.false_eq_true,ite_false,
    overPitch _ _ out,← show LetterRead.draw s a w = w (Fin.natAdd _ 0) from rfl]
  cases LetterRead.draw s a w <;> simp

end
end Gacs.Paper.Frontier.Ribbon

