module

public import Gacs.Paper.Frontier.RainVote

/-! §§14.8 and 19.13. Shrink a two-pass storage claim to local transfers. Subsequent passes do not have to execute correctly on their OTHER pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

abbrev pin (u : Fin 3) (d : Bool) := Slot.box (Slot.vote u.val) d

/-- From the final parity pulse to the final vote, only the idle suffix
of the same pass, other passes and earlier tallies may intervene.
Neighbour scratch and the number of calls at each later age are arbitrary. -/
inductive Running (s : Level) (u : Fin 3) (old : Thread) : Thread → Prop
  | first : Running s u old old
  | write {v : Fin 3} {i t : ℕ} (x : Ten.Input View) (site : i < s.Q)
      (job : slot s v i t x) (late : v = u → 2*s.Q + 3*(plan s v).duration ≤ t)
      (prior : Running s u old x.center.old.narrow) : Running s u old (paint s v t x)
  | tally (x : Ten.Input View) (prior : Running s u old x.center.old.narrow) :
      Running s u old (Rain.cast s x)

def StoreGoal : Prop :=
  ∀ {s : Level} {r : ℕ}, Scale s.plan r → ∀ {u : Fin 3} {old new : Thread},
    Running s u old new → ∀ d, new (pin u d) = old (pin u d)
structure Window (P : Tower) (n r : ℕ) (b : Bool)
    (w : Block (P.floor n).S (P.lev n).Q) where
  left : Fin 3
  right : Fin 3
  apart : left ≠ right
  one : Pass (P.lev n) left b
  two : Pass (P.lev n) right b
  base : Fin 2 → ℕ
  kept : ∀ (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r),
    let i := Scalar.index (P.lev n) g.val k.val
    (¬ ∃ t, base t ≤ i ∧ i < base t+21) →
    ∃ x, Running (P.lev n) left (one.tape (plan (P.lev n) left).duration i) x.center.old.narrow ∧
      Running (P.lev n) right (two.tape (plan (P.lev n) right).duration i) x.center.old.narrow ∧
      Chain (P.lev n) (Rain.cast (P.lev n) x) (Ribbon.sites P n w i).narrow


def WindowGoal : Prop :=
  ∀ {P : Tower} {n r : ℕ} (ok : Scale P.plan r) (b : Bool)
    (w : Block (P.floor n).S (P.lev n).Q), Window P n r b w → label (P:=P) (n:=n) ok w b

end
end Gacs.Paper.Frontier.Cradle.Ballot

