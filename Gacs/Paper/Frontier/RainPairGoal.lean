module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.RainDates
public import Gacs.Paper.Frontier.CradleGoal
public import Gacs.Paper.Frontier.LiftStore
public import Gacs.Paper.Uniform.LiveCallerPin

/-! §§14.8 and 19.13. The relay and parity operation on a signed arm
or a germ. Relative ages here count from the late paid color slot. -/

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
abbrev plan (s : Level) (u : Fin 3) := Header.atLevel s (Slot.vote u.val)
abbrev dst (u : Fin 3) := Live.low (Slot.vote u.val)

/-- Non-member dispatch has no receipt, hold or crossing operations.
The position is folded to the address the site will take on becoming
a member. The actual old registers are the operands. -/
def paint (s : Level) (u : Fin 3) (t : ℕ) (x : Ten.Input View) :=
  firing (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {}) x
    (HomeBand.write ⟨s,x.center.head.addr,t,.color,false,.color,whole (Slot.vote u.val)⟩)

def slot (s : Level) (u : Fin 3) (i t : ℕ) (x : Ten.Input View) :=
  x.center.head.member = false ∧ x.center.head.live = true ∧
  HomeBand.position s x.center.head.addr = i ∧ Rain.clock s x.center.head.age = Rain.turn s u + t

/-- The relay can observe stale values until its wave reaches the pitch. -/
structure Relay (s : Level) (u : Fin 3) (b : Bool) where
  sample : ℕ → ℕ → Thread → Prop
  previous : ∀ i < s.Q, ∀ t < 2*s.Q, ∀ y, sample i (t+1) y →
    ∃ x, slot s u i t x ∧ (i = 0 → x.center.color = b) ∧
      (0 < i → (x.side false).head.live = true ∧
        ∃ k, t ≤ k+1 ∧ k ≤ t+1 ∧ sample (i-1) k (x.side false).old.narrow) ∧
      y = paint s u t x

/-- Actual calls of one three-age pulse. Each column has its own
length and may repeat any age. On a middle call a peer sample
can come from anywhere inside this pulse. No assumed parity bits. -/
structure Beat (s : Level) (u : Fin 3) (z : ℕ) (old next : Plane) where
  calls : ℕ → ℕ
  sample : ℕ → ℕ → Thread
  event : ℕ → ℕ → Ten.Input View
  age : ℕ → ℕ → ℕ
  start : ∀ i < s.Q, sample i 0 = old i
  stop : ∀ i < s.Q, sample i (calls i) = next i
  passage : ∀ i < s.Q, ∃ t < calls i, age i t = 1
  run : ∀ i < s.Q, ∀ t < calls i, let x := event i t
    let a := age i t
    let tick := 2*s.Q + 3*z + a
    a < 3 ∧ slot s u i tick x ∧ x.center.old.narrow = sample i t ∧
    sample i (t+1) = paint s u tick x
  read : ∀ i < s.Q, ∀ t < calls i, age i t = 1 → ∀ d : Bool,
    let j := if d then i+1 else i-1
    (d = false → 0 < i) → j < s.Q →
    ((event i t).side d).head.live = true ∧
    ∃ u ≤ calls j, ((event i t).side d).old.narrow = sample j u

structure Pass (s : Level) (u : Fin 3) (b : Bool) where
  row : Relay s u b
  tape : Parity.Trace
  launch : ∀ i < s.Q, row.sample i (2*s.Q) (tape 0 i)
  gates : ∀ z < (plan s u).duration, Beat s u z (tape z) (tape (z+1))

def bank (p : Pass s u b) (i : ℕ) (d : Bool) :=
  p.tape (plan s u).duration i (Slot.box (Slot.vote u.val) d)

def BankGoal := ∀ {s : Level} {r : ℕ} (ok : Scale s.plan r) {b : Bool} {u : Fin 3}
    (p : Pass s u b) (g : Scalar.Symbols s) (k : Scalar.Bits s r),
    bank p (Scalar.index s g.val k.val) (Scalar.rail s g) =
      Ribbon.symbols s ok (asleep s b) g k

def readAt (x : Ten.Input View) (u : Fin 3) (d : Bool) :=
  x.center.old.narrow (Slot.box (Slot.vote u.val) d)

/-- The two passes are named and the particular sampled slots must
still be present at their local votes. There is no constraint on the
third pass or the old utility. Late calls run the real switch. -/
structure Pair (P : Tower) (n r : ℕ) (b : Bool)
    (w : Block (P.floor n).S (P.lev n).Q) where
  left : Fin 3
  right : Fin 3
  apart : left ≠ right
  one : Pass (P.lev n) left b
  two : Pass (P.lev n) right b
  base : Fin 2 → ℕ
  kept : ∀ (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r),
    let i := Scalar.index (P.lev n) g.val k.val
    let d := Scalar.rail (P.lev n) g
    (¬ ∃ t, base t ≤ i ∧ i < base t+21) →
    ∃ x, readAt x left d = bank one i d ∧ readAt x right d = bank two i d ∧
      Chain (P.lev n) (Rain.cast (P.lev n) x) (Ribbon.sites P n w i).narrow

def VoteGoal : Prop :=
  ∀ {P : Tower} {n r : ℕ} (ok : Scale P.plan r) (b : Bool)
    (w : Block (P.floor n).S (P.lev n).Q), Pair P n r b w → label (P:=P) (n:=n) ok w b

end
end Gacs.Paper.Frontier.Cradle.Ballot

