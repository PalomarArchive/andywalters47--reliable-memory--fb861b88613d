module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.CallerPeerInput

/-! §§10,19.11. Actual scalar observations on the two sides of a physical call at the base, with the one-cell mask and the bottom page decoder both applied. A bad-tagged physical port is never promoted to a member. -/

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

def coupled (s : Level) (q : Ten.Input View) (old : Control.D s) (m : Memory) :=
  q.center.head = Live.face old m.fresh ∧ q.center.old = m

def seen (side : View) (m : Memory) :=
  side.head.live = true ∧ side.old.narrow = m.narrow

def feeds (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  ∃ (aux : ℕ) (advance : Bool) (q : Ten.Input View),
    coupled (P.lev n) q (P.cell n arg.center).2 (bank P n arg.center) ∧
    (∀ r, (P.cell n (arg.side r)).2.kind = .member → seen (q.side r) (bank P n (arg.side r))) ∧
    ∀ k < Live.Ribbon.count, (bank P n y).narrow k =
      (issueWith Live.Recover.Receiver.program (P.lev n) ⟨.guarded,305,aux⟩ q false advance).mail.narrow k

theorem rawSeen {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (live : (q.side r).raw.2.kind = .member) :
    seen ((Live.looks q).side r) (q.side r).scalar := by
  let y := (q.side r).raw
  have yes : y.2.kind.live := by unfold y; rw [live]; trivial
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = y :=
    ite_eq_left yes
  change seen (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)) _
  rw [same,decide_eq_true yes]
  exact ⟨decide_eq_true yes,rfl⟩

theorem bottomSide (P : Tower) (arg : Source P) (r : Bool)
    (live : (P.cell 0 (arg.side r)).2.kind = .member) :
    seen ((looks (Physical.old (neighborhood P.low (triple P arg)))).side r)
      (bank P 0 (arg.side r)) := by
  have e : (arg.side r).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    erw [Tower.cell,ite_eq_left bad] at live
    exact (show (Kind.vac : Kind) ≠ .member by decide) live
  erw [Tower.cell,e] at live
  erw [bank,e]
  let q := neighborhood P.low (triple P arg)
  let u := Physical.old q
  have q₀ : q.side r = siteLetter P.low (arg.side r).1 := by cases r <;> rfl
  have l : (q.side r).1.2.kind = .member := by rw [q₀];exact live
  have h := rawSeen u r l
  have yes : (q.side r).1.2.kind.live := by rw [l]; trivial
  have side : (u.side r).scalar = Physical.memory (siteLetter P.low (arg.side r).1).2 := by
    change Physical.memory (if (q.side r).1.2.kind.live then (q.side r).2 else _) = _
    rw [ite_eq_left yes,q₀]
  rw [side] at h
  exact h

end Field

end
end Gacs.Paper.Frontier.Caller

