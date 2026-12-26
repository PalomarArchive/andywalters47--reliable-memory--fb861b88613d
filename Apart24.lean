module

public import Ports.Filled
public import Calm24
public import Told24
public import Steady24
public import Voice24
public import Sided24

/-! commonLatch on the joint tree, 24 Dec. **Neighbours that overlap the home colony do not count.**

The home colony shows its word throughout the open window (`home_shown`). Two colonies that show a
word are a full body apart (`far_shown`, from `Nineteen.regular … legal`; no damage hypothesis).
A colony one of whose cells passes the gate, at a date kept off both island dates, is whole, so it
too is a full body from the home (`far_speaker`, via the clear twin of `speaker_apart`). So every
neighbour that matters has its band on its own side: only that side's date concerns it. -/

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
open WorkBand.Cycle.Deposit (Airing AiringC)
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o y : ℤ} {c d s t T v₀ v₁ : Time} {lo hi : ℕ → Time}

theorem speaker_apart_calm (A : AiringC e o d t) (init : j.startBirth)
    (shown : j.U.L.present (decoded j.r j.h y t)) : y = o ∨ (j.s.next.B:ℤ) ≤ |y-o| := by
  obtain ⟨x,here,gate⟩ := A.cell
  have open' := soon_open init A.soon
  have calm := A.calm
  obtain ⟨one,half,_⟩ := sizes j
  have early := A.early
  have room := A.room
  have lagged : 11000000000*halfRead j.s ≤ t := le_trans
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) early
  let b := t-11000000000*halfRead j.s
  have lag : b+11000000000*halfRead j.s = t := tsub_add_cancel_of_le lagged
  have ts : MailTime.soon g j e b := by
    refine ⟨?_,(le_self_add.trans lag.le).trans A.soon.2⟩
    rify at early lag one half ⊢; linarith only [early,lag,one,half]
  have room' : d+10*j.s.high+12000000000*halfRead j.s ≤ t := by
    rify at room one ⊢; linarith only [room,one]
  obtain ⟨a,_,at',strip⟩ := Sender.senderStrip init ts calm here gate room' lag
  obtain ⟨v,l,_⟩ := Nineteen.actual j.r j.h j.gridline shown
  have vt := l.1
  have near' := l.2.1
  rw [two_halves,←two_mul] at near'
  have row := (strip.rows v ⟨by
    have := le_self_add.trans at'
    rify at this lag near' ⊢; linarith only [this,lag,near',NNReal.coe_nonneg (halfRead j.s)],vt⟩).cohort
  have other : cohort j.r j.h y v := l.2.2.1.2.2
  rcases lt_trichotomy y o with h|h|h
  · have : y+(j.s.next.B:ℤ) ≤ o := separate_members j.r j.h j.ground.regular other row h
    right; rw [le_abs]; right; omega
  · exact .inl h
  have : o+(j.s.next.B:ℤ) ≤ y := separate_members j.r j.h j.ground.regular row other h
  right; rw [le_abs]; left; omega


/-- The home colony shows its word throughout the open window. -/
theorem home_shown (init : j.startBirth) (soon : MailTime.soon g j e t) :
    j.U.L.present (decoded j.r j.h e.x t) := by
  have o := soon_open init soon
  exact (beforeNext j e ⟨o.1.le,o.2⟩).symm ▸ e.event.2.1

/-- A neighbour that shows a word does not overlap the home colony. -/
theorem far_shown (init : j.startBirth) (soon : MailTime.soon g j e t) (shown : Shown e k o t) :
    (j.s.next.B:ℤ) ≤ |o-e.x| := by
  have me := home_shown init soon
  have legal := (Nineteen.regular j.r j.h j.gridline).legal t
  have a1 : e.x < o → e.x+(j.s.next.B:ℤ) ≤ o := legal e.x o me shown.2
  have a2 : o < e.x → o+(j.s.next.B:ℤ) ≤ e.x := legal o e.x shown.2 me
  have sp := shown.1
  rw [le_abs]
  cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at sp <;> omega

/-- **A neighbour with a cell that passes the gate, at a date off both island dates, does not
overlap the home colony.** -/
theorem far_speaker (clean : Clear24.Clean e v₀ v₁) (init : j.startBirth) (soon : MailTime.soon g j e t)
    (first : e.u+1002*arc j.s ≤ t)
    (out₀ : t+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high+1002*arc j.s ≤ t)
    (out₁ : t+20*j.s.high ≤ v₁ ∨ v₁+20*j.s.high+1002*arc j.s ≤ t)
    (side : Ten.nearSide j.s.next.B e.x k o) (cell : Speaks j o t) : (j.s.next.B:ℤ) ≤ |o-e.x| := by
  obtain ⟨o1,half,big,_⟩ := arc_sizes j
  have mx {a b : Time} (ha : a+1002*arc j.s ≤ t) (hb : b+1002*arc j.s ≤ t) : max a b+1002*arc j.s ≤ t := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  obtain ⟨d,ed,off,dl⟩ : ∃ d, e.u ≤ d ∧ Clear24.Off j v₀ v₁ d t ∧ d+1002*arc j.s ≤ t := by
    rcases out₀ with a|a <;> rcases out₁ with b|b
    · exact ⟨e.u,le_rfl,⟨.inl a,.inl b⟩,first⟩
    · exact ⟨max e.u (v₁+20*j.s.high),le_max_left _ _,⟨.inl a,.inr (le_max_right _ _)⟩,mx first b⟩
    · exact ⟨max e.u (v₀+20*j.s.high),le_max_left _ _,⟨.inr (le_max_right _ _),.inl b⟩,mx first a⟩
    · exact ⟨max (max e.u (v₀+20*j.s.high)) (v₁+20*j.s.high),(le_max_left _ _).trans (le_max_left _ _),
        ⟨.inr ((le_max_right _ _).trans (le_max_left _ _)),.inr (le_max_right _ _)⟩,mx (mx first a) b⟩
  have open' := soon_open init soon
  have calm := clean.band side ed open'.2.le off
  have A : AiringC e o d t := by
    refine ⟨soon,ed,calm,?_,?_,cell⟩
    · rify at first big half o1 ⊢; linarith only [first,big,half,o1]
    rify at dl big half o1 ⊢; linarith only [dl,big,half,o1]
  rcases speaker_apart_calm A init (home_shown init soon) with h|h
  · exfalso
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> omega
  rwa [abs_sub_comm]

#print axioms speaker_apart_calm
#print axioms home_shown
#print axioms far_shown
#print axioms far_speaker
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
