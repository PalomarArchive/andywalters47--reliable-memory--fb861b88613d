module

public import Gacs.Paper.Frontier.CallerPeers

/-! §§9,10,19.7. Interpret the processor tape of one old physical letter. A live right-hand member exposes its actual terminal on the masked port, both for the bottom page and for a level stored in utility bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
namespace Field

theorem truePort {d : ℕ} (q : Ten.Input (Live.Cell s d))
    (live : (q.side true).raw.2.kind = .member) :
    ((Live.looks q).side true).bit = decide ((q.side true).tape 1 = Nine.binaryLetter true) := by
  let y := (q.side true).raw
  have yes : y.2.kind.live := by unfold y; rw [live]; trivial
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side true = y :=
    ite_eq_left yes
  change (examine (q.side true) ((Control.masked (Live.ports q Live.Cell.raw)).side true)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side true).2.kind.live)).bit = _
  rw [same,decide_eq_true yes];rfl

theorem port (P : Tower) (arg : Ten.Input (P.floor n).S)
    (live : (P.cell n (arg.side true)).2.kind = .member) :
    ((portsAt P n arg).side true).head.live = true ∧
    ((portsAt P n arg).side true).bit = terminal P n (arg.side true) := by
  cases n with
  | zero =>
    refine ⟨(bottomSide P arg true live).1,?_⟩
    have e : (arg.side true).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at live
      exact (show (Kind.vac : Kind) ≠ .member by decide) live
    erw [Tower.cell,e] at live
    let q := neighborhood P.low (triple P arg)
    have l : (q.side true).1.2.kind = .member := live
    have yes : (q.side true).1.2.kind.live := by rw [l]; trivial
    rw [portsAt,truePort _ l]
    change decide ((if (q.side true).1.2.kind.live then (q.side true).2 else
      Physical.hidden P.low).1.1 1 = Nine.binaryLetter true) = _
    rw [ite_eq_left yes];rfl
  | succ n =>
    refine ⟨(upperSide P arg true live).1,?_⟩
    let x := upper P n arg
    let q := Access.input x.blur
    obtain ⟨hue,e⟩ := upper_member arg true live
    have c : (q.side true).raw.2.kind = .member := by
      change (x.blur.data.side true).2.1.kind = _
      rw [e];exact live
    rw [portsAt,truePort _ c]
    have back : (q.side true).tape =
        tape P (n+1) (x.blur.data.side true) := rfl
    rw [back,e];rfl

end Field

end
end Gacs.Paper.Frontier.Caller

