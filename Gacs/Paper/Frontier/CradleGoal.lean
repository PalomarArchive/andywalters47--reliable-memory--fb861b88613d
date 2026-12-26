module

public import Gacs.Paper.Frontier.LiftWord
public import Gacs.Paper.Frontier.GlassPlate
public import Gacs.Paper.Frontier.ReachQuickGoal
public import Gacs.Paper.Frontier.BirthEchoGoal

/-! §§14.8, 19.13, 19.5 and 20.3. Physical initialization of a first bank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Template Ribbon Height Start.LiftSlot
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1500000

/-- The two potentially bad intervals are positions on the physical
strip. The hypothesis only concerns the particular rail being sampled.
All other registers and all ignored addresses may be arbitrary. -/
def label {P : Tower} {n r : ℕ} (ok : Scale P.plan r)
    (w : Block (P.floor n).S (P.lev n).Q) (b : Bool) :=
  let s := P.lev n
  ∃ base : Fin 2 → ℕ, ∀ (i : Scalar.Symbols s) (k : Scalar.Bits s r),
    let x := Scalar.index s i.val k.val
    (sites P n w x).narrow (Slot.box Slot.util (Scalar.rail s i)) ≠
       Ribbon.symbols s ok (asleep s b) i k →
    ∃ t, base t ≤ x ∧ x < base t+21

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

def signedAt (x : ℤ) (v : Time) (b : Bool) :=
  let a := Ribbon.receiver305 g
  label (P:=a.frame) (n:=j.n) a.scale (Nineteen.block j.s j.L j.h x v) b

/-- An initial switch has the full wide early guard. A later birth
has only the narrower date0 guard. No reliable upper history is needed. -/
def Opening : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    WorkBand.Cycle.MailTime.seen g j → Stage.evaluated Assembly.receiver g j →
    ∀ x v, j.startCapture x v → WorkBand.Cycle.Entry j x v →
      ∃ b, signedAt g j x v b

def Arriving : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Born),
    ∃ b, signedAt g j e.x e.v b

def ReadGoal : Prop :=
  (Opening → Ignition.Printed) ∧
  (Arriving → ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Born),
    Newborn.Impression j e) ∧
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) x t b,
    signedAt g j x t b →
    content j.r.tracks (Nineteen.block j.s j.L j.h x t) =
      asleep j.s (j.r.tracks.hue (Nineteen.block j.s j.L j.h x t))

end
end Gacs.Paper.Frontier.Cradle
