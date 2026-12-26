module

public import Gacs.Paper.Frontier.ShelterTime
public import Gacs.Paper.Frontier.WorkBandObligation
public import Gacs.Paper.Frontier.Crown
public import Gacs.Paper.Frontier.Foundation

/-! §§16–17 → §20.2. Supply the clock path only on remaining physical
obstructions. For a second capture, two actual protected launches are
available once that predecessor window recovers. Transport of any one
changed header from that pair suffices without neighbour agreement. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage Stage.Pending Stage.Ballot Loading _root_.Gacs.Paper.Frontier.WorkBand.Cycle
set_option maxRecDepth 3800
set_option maxHeartbeats 1000000

inductive Interrupted {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Pending) (w : Time) : Prop
  | divide (b u a t : Time) (k : ℕ) (jump : b ≤ u) (close : u ≤ b+36*j.s.high)
      (dry : j.clearBand e.y u e.v) (how : b = w ∨ e.After w b u)
      (late : u+j.s.high ≤ a) (core : Core j.s k) (run : e.Restart w b a t k)
      (whereFrom : e.evidence w b a t) (branch : e.disputed w b a t)
  | terminal (t b u : Time) (danger : e.NearCut w t b u)

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Pending)

def Forwarded (q : j.RecoveryWindow) (old : j.U.S) :=
  ∃ (i : Ten.Input j.U.S) (b : Bool), i.center = old ∧
    Caller.FromHold (Ribbon.receiver305 g) j q.y q.v (b,j.U.Tr i)

def account :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ u z, e.Successive u z w ∧ scar e u w ∧
      ∃ q : j.RecoveryWindow, q.y = e.y ∧ q.a = e.a ∧ q.u = u ∧ q.v = w ∧
        (q.recovery → Shelter.Launched q) ∧
        (q.recovery → Shelter.Launched q → ¬Forwarded g j q (e.readAt u))) ∨
     (e.roomAt w ∧ Interrupted e w ∧ scar e w e.v))

def TraceFilterGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Pending),
    waiting e → account g j e

end
end Gacs.Paper.Frontier.WorkBand

