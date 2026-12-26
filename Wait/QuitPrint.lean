module

public import Vote.Terminal
public import Gacs.Paper.Frontier.GuardPrintTag

/-! CLAUDE_1 (helper), 23 December 2026. §§19.6–7. An undamaged pass whose transition orders the upper
letter to leave prints the leave tag: bit 1 at the mouth and bit 0 next to it. -/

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

namespace Quit
open Orders
open Caller

/-- The order word is 1 when the new letter is vacant. -/
theorem cleared (v : Literal p m) (x : Sample) (gone : (Template.next x).kind = .vac)
    (j : Fin (x.slots.bus x.bottom).orderBits) :
    (x.slots.bus x.bottom).order (v.out (extra m) (suffix m) x) j = (1:ℕ).testBit j.val := by
  let b := x.slots.bus x.bottom
  let u := (v.program (extra m) (suffix m)).rows calls
  let n : Fin x.q := Fin.natAdd (b.control+b.utility) (Fin.natAdd b.portBits j)
  have a : n.val = x.order+j.val := (Nat.add_assoc _ _ _).symm
  change Boot.out u x n = _
  have k := narrow_room x
  have g : Binary.width x.s ≤ x.trailer := Nat.le_add_right _ _
  rw [Boot.outside _ _ _ (Or.inr (by omega)),Template.Rows.bits,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    a,Nat.add_sub_cancel_left]
  have e : u.order x = 1 := ite_eq_left (show Writer.resetAt x from Or.inl gone)
  rw [e]

variable {z : Ten.Input j.U.S}
theorem emit (idx : ℕ) (small : idx ≤ 1)
    (gone : ((machine v).updated (message D.toTower j.n z)).kind = .vac) :
    ∃ pos : Fin (message D.toTower j.n z).q,
      1+pos.val = Wave.mouth j.s+idx ∧
      Desk.answer (machine v) (message D.toTower j.n z) pos = (1:ℕ).testBit idx := by
  let x := message D.toTower j.n z
  let B := x.slots.bus x.bottom
  let a : Fin B.orderBits := ⟨idx,lt_of_le_of_lt small (Orders.width j.s)⟩
  have bye : (Template.next x).kind = .vac := by
    change (Control.put _ _).kind = .vac at gone
    rw [Control.put_kind] at gone
    exact gone
  have h := cleared v x bye a
  refine ⟨Fin.natAdd x.trailer (Fin.natAdd 3 a),?_,h⟩
  change 1+(Binary.width j.s.next+utility j.s.next+(3+idx)) = _
  unfold Wave.mouth payloadStart
  omega

end Quit
end
end Gacs.Paper.Frontier.WorkBand

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover

/-- The two physical tag bits of a pass that orders the letter to leave. -/
structure Leaving (e : j.RecoveryWindow) (r : Fin 3) (a b : Time) : Prop where
  low : ∀ u ∈ Set.Icc a b,
    Banks.openAt j.s r ≤ heightAt j e.y (Wave.mouth j.s) u →
    heightAt j e.y (Wave.mouth j.s) u < Banks.openAt j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
    Caller.Field.terminal (Ribbon.receiver305 g).frame j.n
      (j.h (point j e.y (Wave.mouth j.s)) u) = true
  high : ∀ u ∈ Set.Icc a b,
    Banks.openAt j.s r ≤ heightAt j e.y (Wave.mouth j.s+1) u →
    heightAt j e.y (Wave.mouth j.s+1) u < Banks.openAt j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
    Caller.Field.terminal (Ribbon.receiver305 g).frame j.n
      (j.h (point j e.y (Wave.mouth j.s+1)) u) = false

theorem Record.leaving (p : Record e r) (gone : (issuedBy (g:=g) p.arg).kind = .vac) :
    Leaving e r p.a p.b := by
  let a := Ribbon.receiver305 g
  have w : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have h := Banks.size j.s p.run.passage.room
  have door := Orders.door (j:=j) (sized a) p.arg
  have long : Live.Parity.Pulse.fee j.s = 347*j.s.Q := rfl
  have bit (idx : ℕ) (small : idx ≤ 1) (t : Time) (date : t ∈ Set.Icc p.a p.b)
      (low : Banks.openAt j.s r ≤ heightAt j e.y (Wave.mouth j.s+idx) t)
      (high : heightAt j e.y (Wave.mouth j.s+idx) t < Banks.openAt j.s r + 4*j.s.Q + 2*Wave.mouth j.s) :
      Caller.Field.terminal (Ribbon.receiver305 g).frame j.n
        (j.h (point j e.y (Wave.mouth j.s+idx)) t) = (1:ℕ).testBit idx := by
    unfold Banks.openAt at low high
    obtain ⟨f,hf⟩ := p.cutLate (i:=Wave.mouth j.s+idx) (by omega) date (by omega) (by omega)
    obtain ⟨pos,site,yes⟩ := Quit.emit (v:=Live.Recover.Receiver.literal 305 128) (j:=j) idx small gone
    have e₁ := f.answerFrom (sized a) p.feeds p.beforeInit pos
    rw [hf,site,←j.gridline] at e₁
    exact terminalScan _ _ _ (e₁.trans (congrArg Nine.binaryLetter yes))
  exact ⟨fun t date low high => bit 0 (by decide) t date low high,
    fun t date low high => bit 1 le_rfl t date low high⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any.Record.leaving
