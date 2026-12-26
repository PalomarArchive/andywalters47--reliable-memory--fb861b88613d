module

public import Gacs.Paper.Frontier.WorkBandCut
public import Gacs.Paper.Frontier.WorkBandAnswer
public import Gacs.Paper.Frontier.CallerPeerInput

/-! §§19.5–7. A physical terminal on any level, at a real observation
inside the late part of a passage, contains the corresponding bit
of the emitted control. The interpreter supplies the bit directly
even on inputs whose other fields are not valid codewords. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


theorem terminalScan (P : Tower) (n : ℕ) (z : (P.floor n).S) {b : Bool}
    (h : scan P n z 1 = Nine.binaryLetter b) :
    Caller.Field.terminal P n z = b := by
  have eq : Caller.Field.tape P n z = scan P n z := by cases n <;> rfl
  rw [Caller.Field.terminal,eq,h]
  cases b <;> decide

theorem controlDig (z : Sample) (w : Writer) (pos : Fin (Binary.width z.s)) :
    ∃ idx : Fin z.q, 1+idx.val = pos.val+1 ∧
      Desk.answer w z idx = Binary.code (w.updated z) pos := by
  let bus := z.slots.bus z.bottom
  let idx : Fin z.q := Fin.castAdd bus.tail (Fin.castAdd bus.utility pos)
  refine ⟨idx,?_,?_⟩
  · change 1+pos.val = pos.val+1
    exact Nat.add_comm 1 pos.val
  exact congrFun (w.control Template.calls z) pos

theorem digit {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (before : Wave.origin j.s r + 3*Eval.unit j.s ≤ heightAt j o i t)
    (after : heightAt j o i t ≤ Wave.origin j.s r + Eval.span j.s)
    (feedIn : Feeds j o lo hi r a) (pos : Fin (Binary.width j.s.next)) :
    Caller.Field.terminal D.toTower j.n (j.h (point j o (pos.val+1)) t) =
      Binary.code ((machine v).updated (message D.toTower j.n a)) pos := by
  obtain ⟨g,hg⟩ := b.cutAt on date before after
  obtain ⟨idx,val,dig⟩ := controlDig (message D.toTower j.n a) (machine v) pos
  have e := g.answer eq feedIn idx
  rw [hg,val,←j.gridline] at e
  rw [dig] at e
  exact terminalScan _ _ _ e

end
end Gacs.Paper.Frontier.WorkBand
