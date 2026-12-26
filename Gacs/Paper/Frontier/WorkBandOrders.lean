module

public import Gacs.Paper.Frontier.WorkBandCapture

/-! §19.6. The two low order bits are enough to identify a Wipe.
Trace only these and the three raw command digits, so clipping the
high part of a stored integer cannot affect the conclusion. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

namespace Orders
open Caller
variable {k : ℕ}

def items (P : Tower) (n : ℕ) (z : (P.floor n).S) :=
  (Caller.bank P n z).votes

def screen (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) :=
  Live.ports (Field.portsAt P n i) View.out

def code (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) :=
  Live.collect (P.lev n) (utility (P.lev n).next) (screen P n i)

def returned (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) (z : (P.floor n).S) :=
  (items P n z).command = (code P n i).command ∧
    (items P n z).joined % 4 = (code P n i).joined % 4 ∧
    (items P n z).broadcast % 4 = (code P n i).broadcast % 4 ∧
    (items P n z).order % 4 = (code P n i).order % 4

theorem width (s : Level) : 2 ≤ Store.wide s := by
  unfold Store.wide Bus.orderBits
  omega

theorem modFour (n : ℕ) (h : 2 ≤ k) : n % 2^k % 4 = n % 4 := by
  have d : 4 ∣ (2:ℕ)^k := pow_dvd_pow 2 h
  exact Nat.mod_mod_of_dvd _ d

theorem base {i : Caller.Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    returned P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let d := (Physical.switch P.jobs q).effect.mail
  have w : items P 0 z = {Store.clipped P.low d with localBits := d.votes.localBits} := by
    rw [items,Caller.baseMemory step]
    exact (Store.read_fields P.low d.votes.localBits d).1
  rw [returned,w]
  exact ⟨rfl,modFour d.votes.joined (width P.low),modFour d.votes.broadcast (width P.low),
    modFour d.votes.order (width P.low)⟩

theorem level {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (shape : Shape m (Caller.upper P n i)) : returned P (n+1) i z := by
  have act := Caller.registered same step occupied shape
  exact ⟨act.command,congrArg (· % 4) act.joined,congrArg (· % 4) act.broadcast,
    congrArg (· % 4) act.order⟩

theorem all {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (eq : Equipped P v) (step : Ten.produced (P.floor n).L (P.floor n).Tr i z)
    (occupied : (P.cell n z).2.kind.live) : returned P n i z := by
  cases n with
  | zero => exact base step
  | succ n =>
    let arg : Ten.Input (P.floor (n+2)).S :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact level eq.rule step occupied ((eq.job (n+1) arg).shape _ rfl)

end Orders
end
end Gacs.Paper.Frontier.WorkBand
