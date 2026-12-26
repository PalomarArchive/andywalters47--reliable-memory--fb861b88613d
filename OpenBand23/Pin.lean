module

public import Sunrise23.Pin

/-! A common early logical date. Each receiver side may sample a sender
before Legalize or after the six passes, or receive silence. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.OpenBand23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Gap15 Seventeen.Locus
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime WorkBand.Loading WorkBand.Loading.Post
open Gacs.Paper.Uniform Live Live.Desk Live.Parity Live.Recover Template
open Sunrise23
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000

variable {g : Goal} {j : MachineStage g}

def outside (s : Level) (a : ℕ) : Prop :=
  a + Live.margin s ≤ Legal.enter s ∨ Warp.ready (localVisit s 0) + 25000000000*s.Q ≤ a

def pickup (e : j.Task) (hi t : Time) (k : Bool) (o : ℤ) (T : Time) :=
  ∀ i lane, uses j.s i lane → ∃ v, Gate j e.x (seedAt j.s e.u) hi i v ∧
    ∃ w ∈ Set.Icc t T, Post.digit j e.x i v k lane =
      Serving.plane j o w i (Slot.box Slot.util lane)

def contact (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  ∃ (o x : ℤ) (d T : Time),
    Ten.nearSide j.s.next.B e.x k o ∧
    t+11000000000*halfRead j.s = T ∧
    j.clearBand o d T ∧ d+10*j.s.high+12000000000*halfRead j.s ≤ T ∧
    d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s ∧
    belonging j.A o x T ∧ Live.safe j.s (some (j.data x T).core.val.age.val) = true ∧
    outside j.s (j.data x T).core.val.age.val ∧ pickup e hi t k o T ∧
    (seenLetter j.U.L ((atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi).side k) →
      tagged (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi k
        (decide (o = Ten.shift e.x k j.s.next.B ∧ j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h o t))))

def caseAt (e : j.Task) : Prop :=
  ∃ hi t, early e hi ∧ soon g j e t ∧ ∀ k, contact e hi t k ∨ silent e hi t k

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

theorem includes {e : j.Task} (old : Sunrise23.caseAt e) : caseAt e := by
  obtain ⟨hi,t,span,time,_,sides⟩ := old
  refine ⟨hi,t,span,time,?_⟩
  intro k
  rcases sides k with hit | off
  · obtain ⟨o,x,d,T,near,lag,dry,room,long,here,margin,cool,pick,tag,_⟩ := hit
    exact .inl ⟨o,x,d,T,near,lag,dry,room,long,here,
      decide_eq_true ⟨margin,cool.trans (Nat.le_add_right _ _)⟩,
      .inl (cool.trans (Nat.le_add_right _ _)),pick,fun _ => tag⟩
  exact .inr off

end
end Gacs.Paper.Frontier.Cradle.Glass.OpenBand23
