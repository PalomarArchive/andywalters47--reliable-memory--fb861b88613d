module

public import Ports.Filled
public import Band24

/-! commonLatch, clear twin of `Ports.Told` (CLAUDE_1's proofs, unchanged but for one line): the strike
hypotheses `near hit off` are replaced by what they were used for, `calm : j.clearBand o d T`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o x : ℤ} {c d s t T v₀ : Time} {lo hi : ℕ → Time} {r : ℕ}

/-- **A cell that passes the gate belongs to a whole colony which shows its latest word.** -/
theorem told_calm (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (calm : j.clearBand o d T) (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true) :
    members j.r j.h o T ∧ ∃ f, currentWord j.r j.h o f T ∧ j.paints (decoded j.r j.h o T) (wordOf j o f) := by
  have open' := soon_open init soon
  obtain ⟨one,half,_⟩ := sizes j
  have lagged : 11000000000*halfRead j.s ≤ T := le_trans
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) early
  let t := T-11000000000*halfRead j.s
  have lag : t+11000000000*halfRead j.s = T := tsub_add_cancel_of_le lagged
  have ts : MailTime.soon g j e t := by
    refine ⟨?_,(le_self_add.trans lag.le).trans soon.2⟩
    rify at early lag one half ⊢; linarith only [early,lag,one,half]
  have room' : d+10*j.s.high+12000000000*halfRead j.s ≤ T := by
    rify at room one ⊢; linarith only [room,one]
  obtain ⟨a,_,at',strip⟩ := Sender.senderStrip init ts calm here gate room' lag
  have row : members j.r j.h o T := strip.rows T ⟨(le_self_add.trans at').trans (le_self_add.trans lag.le),le_rfl⟩
  have stop : T+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h1 : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
    have h2 := open'.2
    have nx := (sizes j).2.2
    rify at h1 h2 nx half one ⊢; linarith only [h1,h2,nx,half,one]
  have ea : e.a ≤ T := (Twenty.first j.r j.h e.event).1.trans open'.1.le
  obtain ⟨c,sup⟩ := Sender.word_current init wide side (fun a ha => j.arm_visible wide (side_near side) ha stop) ea stop row
    here gate calm room
  obtain ⟨f,_,cur,eq⟩ := Sender.shown_word init wide side open' sup
  exact ⟨row,f,cur,eq⟩

/-- **Where nobody is shown, a cell that passes the gate holds a word without a letter.** -/
theorem unread_calm (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (calm : j.clearBand o d T) (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true) (dark : ¬Shown e k o T) :
    members j.r j.h o T ∧ ∃ f, currentWord j.r j.h o f T ∧ ¬j.U.L.present (wordOf j o f) := by
  obtain ⟨row,f,cur,eq⟩ := told_calm init wide calm side soon early room here gate
  exact ⟨row,f,cur,fun p => dark ⟨side,(j.paints_present eq).mpr p⟩⟩

#print axioms told_calm
#print axioms unread_calm
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
