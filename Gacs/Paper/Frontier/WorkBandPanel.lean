module

public import Gacs.Paper.Frontier.WorkBandDigit

/-! §19.6 on the physical floor. Each of the six local decision
bits reads an actual work digit or one adjacent old vote. A column
at the edge needs the inward side only. No exterior state is fixed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

namespace Ballots
open Caller
variable {l : Eval.Lane}

def held (P : Tower) (n : ℕ) (z : (P.floor n).S) (r : Fin 3) (l : Eval.Lane) :=
  (Caller.bank P n z).votes.localBits r l

def position (P : Tower) (n : ℕ) (z : (P.floor n).S) :=
  (P.cell n z).2.core.val.addr.val

def heading (P : Tower) (n : ℕ) (z : (P.floor n).S) (l : Eval.Lane) :=
  decide (position P n z < (Eval.target (P.lev n) l:ℤ))

def shield (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (l : Eval.Lane) :=
  position P n q.center ≠ (Eval.target (P.lev n) l : ℤ) →
    (P.cell n (q.side (heading P n q.center l))).2.kind = .member

def copy (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (r : Fin 3) (l : Eval.Lane) :=
  if position P n q.center = (Eval.target (P.lev n) l:ℤ)
  then Field.terminal P n q.center
  else held P n (q.side (heading P n q.center l)) r l

def move (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (z : (P.floor n).S) :=
  ∀ r l, shield P n q l →
    held P n z r l =
      if (command P n q.center).capture r.val then copy P n q r l else held P n q.center r l

theorem rawSide {k : ℕ} (q : Ten.Input (Live.Cell s k)) (b : Bool)
    (live : (q.side b).raw.2.kind = .member) :
    ((Live.looks q).side b).old = (q.side b).scalar := by
  let y := (q.side b).raw
  have yes : y.2.kind.live := by unfold y; rw [live]; trivial
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side b = y :=
    ite_eq_left yes
  change (examine (q.side b) ((Control.masked (Live.ports q Live.Cell.raw)).side b)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side b).2.kind.live)).old = _
  rw [same,decide_eq_true yes]
  rfl

theorem baseSide (P : Tower) (arg : Caller.Source P) (b : Bool)
    (live : (P.cell 0 (arg.side b)).2.kind = .member) :
    ((Field.portsAt P 0 arg).side b).old = Caller.bank P 0 (arg.side b) := by
  have e : (arg.side b).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    erw [Tower.cell,ite_eq_left bad] at live
    exact (show (Kind.vac : Kind) ≠ .member by decide) live
  erw [Tower.cell,e] at live
  erw [Caller.bank,e]
  let q := neighborhood P.low (Caller.triple P arg)
  have q₀ : q.side b = siteLetter P.low (arg.side b).1 := by cases b <;> rfl
  have l : (q.side b).1.2.kind = .member := by rw [q₀];exact live
  have yes : (q.side b).1.2.kind.live := by rw [l]; trivial
  rw [Field.portsAt,rawSide _ _ l]
  change Physical.memory (if (q.side b).1.2.kind.live then (q.side b).2 else _) = _
  rw [ite_eq_left yes,q₀]
  rfl

theorem bottom {i : Caller.Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) : move P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let d := (Physical.switch P.jobs q).effect.mail
  let x := Field.portsAt P 0 i
  let a := (Physical.config P.low P.jobs).upperUtility
  have write : (Caller.bank P 0 z).votes.localBits =
      (Live.collect P.low a (Live.ports x View.out)).localBits := by
    rw [Caller.baseMemory step]
    have h := congrArg Votes.localBits (Store.read_fields P.low d.votes.localBits d).1
    exact h
  have head : x.center.out.addr = position P 0 i.center := by
    erw [position,Tower.cell,Caller.oldTag step];rfl
  have age : Live.clock P.low x.center.out.age = command P 0 i.center := by
    erw [command,Tower.cell,Caller.oldTag step];rfl
  have old : x.center.out.old = (Caller.bank P 0 i.center).votes := by
    erw [Caller.bank,Caller.oldTag step];rfl
  intro r l kept
  unfold held
  rw [write]
  change (if (Live.clock P.low x.center.out.age).capture r.val then
      (if x.center.out.addr == (Eval.target (P.lev 0) l:ℤ) then x.center.out.digit
      else (x.side (decide (x.center.out.addr < (Eval.target (P.lev 0) l:ℤ)))).out.old.localBits r l)
    else x.center.out.old.localBits r l) = _
  simp only [head,age,old,beq_iff_eq,copy]
  split
  · split
    · rfl
    rename_i h
    have read := baseSide P i _ (kept h)
    exact congrArg (fun m : Memory => m.votes.localBits r l) read
  rfl

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
