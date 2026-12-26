module

public import Gacs.Paper.Frontier.ReceiptChannelOriginPin

/-! §18.1. The receiver and both kinds of carrier read the actual selected old encoded narrow bank across both physical and upper masks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
open Caller Caller.Field Reserve.Bus Loading.Post Live.Desk
open Template
open scoped Template.Eval
variable {s : Level} {n : ℕ}

private theorem capturedFace {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (live : (q.side r).raw.2.kind.live) :
    Caller.Field.seen ((Live.looks q).side r) (q.side r).scalar := by
  let y := (q.side r).raw
  have yes : y.2.kind.live := live
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = y :=
    ite_eq_left yes
  change Caller.Field.seen (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)) _
  rw [same,decide_eq_true yes]
  exact ⟨decide_eq_true yes,rfl⟩

private theorem capturedBase (P : Tower) (arg : Source P) (r : Bool)
    (live : (P.cell 0 (arg.side r)).2.kind.live) :
    Caller.Field.seen ((looks (Physical.old (neighborhood P.low (Caller.triple P arg)))).side r)
      (Caller.bank P 0 (arg.side r)) := by
  have e : (arg.side r).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    erw [Tower.cell,ite_eq_left bad] at live
    exact live.1 rfl
  erw [Tower.cell,e] at live
  erw [Caller.bank,e]
  let q := neighborhood P.low (Caller.triple P arg)
  let u := Physical.old q
  have q₀ : q.side r = siteLetter P.low (arg.side r).1 := by cases r <;> rfl
  have l : (q.side r).1.2.kind.live := by rw [q₀];exact live
  have h := capturedFace u r l
  have yes : (q.side r).1.2.kind.live := l
  have side : (u.side r).scalar = Physical.memory (siteLetter P.low (arg.side r).1).2 := by
    change Physical.memory (if (q.side r).1.2.kind.live then (q.side r).2 else _) = _
    rw [ite_eq_left yes,q₀]
  rw [side] at h
  exact h

private theorem capturedAbove (P : Tower) (arg : Ten.Input (P.floor (n+1)).S) (r : Bool)
    (live : (P.cell (n+1) (arg.side r)).2.kind.live) :
    Caller.Field.seen ((looks (input (upper P n arg).blur)).side r) (Caller.bank P (n+1) (arg.side r)) := by
  let x := upper P n arg
  let q := input x.blur
  obtain ⟨hue,e⟩ := upper_seen arg r live
  have c : (q.side r).raw.2.kind.live := by
    have d : (q.side r).raw.2 = (x.blur.data.side r).2.1 := by cases r <;> rfl
    rw [d,e]
    exact live
  have h := capturedFace q r c
  refine ⟨h.1,h.2.trans ?_⟩
  let aux (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Nat.ofBits (((P.slots n).bus (P.lev n)).utilityOfAux z.2.2)
  let center (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Store.load (P.lev (n+1)) (fun _ _ => false)
      (Table.high Access.Local (aux z) / Boot.base x / Boot.base x)
  have back : (q.side r).scalar.narrow = (center (x.blur.data.side r)).narrow := by
    cases r <;> rfl
  rw [back,e];rfl

theorem narrow (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S)
    (d : Bool) (live : (P.cell n (q.side d)).2.kind.live) :
    Caller.Field.seen ((Caller.Field.portsAt P n q).side d) (Caller.bank P n (q.side d)) := by
  cases n with
  | zero => exact capturedBase P q d live
  | succ n => exact capturedAbove P q d live

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
