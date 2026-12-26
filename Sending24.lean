module

public import Ports.Filled
public import Calm24
public import Told24

/-! commonLatch, clear twin of `Ports.Sending.told_fresh` (CLAUDE_1's proof, unchanged but for two lines): the
strike hypotheses `near hit start off` are replaced by what they were used for, `calm : j.clearBand o d T`,
and `told` by `told_calm`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a d f t T v₀ : Time} {e : j.Task} {k : Bool} {scar : Fin 2 → ℕ}

/-- The latest word of a neighbour which passes the gate, and its period, which has not ended. -/
theorem told_fresh_calm (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (calm : j.clearBand o d T) (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true) :
    members j.r j.h o T ∧ ∃ f, currentWord j.r j.h o f T ∧ j.paints (decoded j.r j.h o T) (wordOf j o f) ∧
      T+10000000000*halfRead j.s ≤ f+2*j.s.next.high ∧
      ∀ {q : j.RecoveryWindow} {i m}, q.y = o → q.v = T → q.u = f → Ascent q i m → False := by
  have open' := soon_open init soon
  obtain ⟨one,half,nx⟩ := sizes j
  obtain ⟨row,_⟩ := told_calm init wide calm side soon early room here gate
  have stop : T+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h1 : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
    have h2 := open'.2
    rify at h1 h2 nx half one ⊢; linarith only [h1,h2,nx,half,one]
  have ea : e.a ≤ T := (Twenty.first j.r j.h e.event).1.trans open'.1.le
  obtain ⟨c,sup,last,_,recent,ends⟩ := Sender.word_fresh init wide side
    (fun a ha => j.arm_visible wide (side_near side) ha stop) ea stop row here gate calm room
  obtain ⟨f,cf,cur,eq⟩ := Sender.shown_word init wide side open' sup
  have same : f = c := le_antisymm (le_of_not_gt fun h => last f h cur.1.2.1 cur.1.1) cf
  subst same
  exact ⟨row,f,cur,eq,recent,ends⟩

#print axioms told_fresh_calm
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
