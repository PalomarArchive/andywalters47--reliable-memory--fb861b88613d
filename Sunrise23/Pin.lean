module

public import Gacs.Paper.Frontier.ReceiptWindowGoal
public import Gacs.Paper.Frontier.DuetArrivalBit
public import Gacs.Paper.Frontier.ReceiptCrossStamp
public import Survey23.Result

/-! A shared observation date with direct, possibly staggered, physical pickups.
The sender's decoded letter and the dates of its captures are deliberately absent. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Sunrise23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Gap15 Seventeen.Locus
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime WorkBand.Loading WorkBand.Loading.Post
open Gacs.Paper.Uniform Live
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000

variable {g : Goal} {j : MachineStage g}

def live (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  ∃ (o x : ℤ) (d T : Time),
    Ten.nearSide j.s.next.B e.x k o ∧
    t+11000000000*halfRead j.s = T ∧
    j.clearBand o d T ∧ d+10*j.s.high+12000000000*halfRead j.s ≤ T ∧
    d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s ∧
    belonging j.A o x T ∧ Live.margin j.s < (j.data x T).core.val.age.val ∧
    (j.data x T).core.val.age.val+Live.margin j.s ≤ j.s.compute ∧
    (∀ i lane, uses j.s i lane → ∃ v, Gate j e.x (seedAt j.s e.u) hi i v ∧
      ∃ w ∈ Set.Icc t T, Post.digit j e.x i v k lane =
        Serving.plane j o w i (Slot.box Slot.util lane)) ∧
    tagged (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi k
      (decide (o = Ten.shift e.x k j.s.next.B ∧ j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h o t))) ∧
    j.U.L.present ((atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi).side k)

def silent (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  stopped (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi k (fun _ _ => false) ∧
    ∀ o, Ten.nearSide j.s.next.B e.x k o →
      ∀ w, w ≤ t → t < w+Nineteen.lookback j.s → ¬cohort j.r j.h o w

def early (e : j.Task) (hi : Time) : Prop :=
  Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) ∧
    e.u ∈ Set.Icc (seedAt j.s e.u) hi ∧
    seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ e.v

def caseAt (e : j.Task) : Prop :=
  ∃ hi t, early e hi ∧ soon g j e t ∧ (∃ k, live e hi t k) ∧
    ∀ k, live e hi t k ∨ silent e hi t k

def answer (e : j.Task) : Prop :=
  ∃ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) ∧
    e.u ∈ Set.Icc (seedAt j.s e.u) hi ∧
    seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ e.v ∧
    ∃ t, soon g j e t ∧ ViewAt g j e hi t

def classGoal (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → caseAt e → answer e

def remaining (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → ¬caseAt e → answer e

theorem restore (paid : classGoal j) (rest : remaining j) : MailTime.Window g j := by
  intro e cold wide thin free
  by_cases h : caseAt e
  · exact paid e cold wide thin free h
  exact rest e cold wide thin free h

end
end Gacs.Paper.Frontier.Cradle.Glass.Sunrise23
