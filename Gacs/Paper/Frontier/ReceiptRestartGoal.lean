module

public import Gacs.Paper.Frontier.ReceiptExtended
public import Gacs.Paper.Frontier.FloorReturnUse
public import Gacs.Paper.Frontier.ReceiptCoilTrial

/-! §19.2–19.5,20.7. A clean predecessor supplies the true renewal
at each pitch and the exact donor codeword for the two-hole argument.
There is no assumption of an already valid common date for that predecessor.
The next date need not equal a local trigger on either side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

def renewed (o : ℤ) (v : Time) :=
  ∃ b : j.Task, b.clearWork ∧ b.x = o ∧ b.v = v

def allReady : Prop :=
  ∀ i, Preserve.watched j i →
    Post.legalAt j.s (Live.margin j.s) (Post.memory j e.x i (seedAt j.s e.u)).latch

def taggedAt (cut t : Time) (d : Bool) :=
  let terminalMap := terminal g j e cut
  backed g j e d (terminalMap.roll (fun _ => 0) d)
    (terminalMap.pin (Ribbon.receiver305 g) j (fun _ => 0) d) t

def WindowTest : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) →
    let lo := seedAt j.s e.u
    ∀ hi cut, Stretch j e.x lo hi (j.s.Q/2) → e.u ∈ Set.Icc lo hi →
      lo+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v → lateBlock g j e hi cut →
      (¬renewed g j e.x e.u → allReady g j e) ∧
      (∀ i, Preserve.watched j i →
        Coil.paidRisks j e.x lo hi cut i (Live.margin j.s) (deadline j.s)) ∧
      ((∀ i, Preserve.watched j i → (Post.memory j e.x i cut).latch.receiving = false) →
        ∃ t, soon g j e t ∧ ∀ d, taggedAt g j e cut t d)

def RestartGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    (∀ b : j.Task, b.clearWork → decoded j.r j.h b.x b.v = j.U.L.vacancy.vac ∨
      (Entry j b.x b.v ∧
       Reopen.PreparedAt (Ribbon.receiver305 g) j b.x (seedAt j.s b.v) ∧
       Post.native (Ribbon.receiver305 g) j b.x b.v)) ∧
    (∀ e : j.Task, renewed g j e.x e.u → allReady g j e ∧
      Post.native (Ribbon.receiver305 g) j e.x e.u) ∧
    (WindowTest g j → Window g j)
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
