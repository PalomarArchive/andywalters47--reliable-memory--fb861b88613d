module

public import Centre22.Thrice
public import Centre22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Home
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Seventeen
variable {T L jump : Time}

def PaidAt (j : MachineStage g) (o : ℤ) (a b : Time) :=
  ∀ s ∈ Set.Icc a b, ∀ x, belonging j.A o x s → j.PaidExit x s

theorem exceptional (miss : ¬PaidAt j o a b) :
    ∃ x u v, u ∈ Set.Icc a b ∧ ExceptionalExit j o x u v := by
  contrapose! miss
  intro u date x here t read gone
  by_contra unpaid
  obtain ⟨ending,doomed⟩ := (Stage.exit_kind (j:=j) (x:=x) (u:=u) here.2 read gone).resolve_right unpaid
  have unusual : j.dieLeft x u ≠ 1 ∨ braced (Seventeen.neighborsAt j.A x u) := by
    by_cases due : j.dieLeft x u = 1
    · exact .inr (Classical.byContradiction fun no => unpaid ⟨due,no⟩)
    exact .inl due
  exact miss x u t date ⟨read,read.before,read.short,here,gone,ending,doomed,unusual⟩

/-- An unpaid exit in each of three trials would lose one of the two exit sites twice.
Use the real read times, including the time to complete the first write. -/
theorem paid_trial (init : j.startBirth) (dry : j.clearBand o d T)
    (start : d+10*j.s.high ≤ w) (gap : L+j.s.high ≤ jump)
    (room : jump+jump+L ≤ 200000000000000*j.s.high) (done : w+(jump+jump)+L ≤ T) :
    ∃ a ∈ Set.Icc w (w+(jump+jump)), PaidAt j o a (a+L) := by
  by_cases first : PaidAt j o w (w+L)
  · exact ⟨w,⟨le_rfl,le_self_add⟩,first⟩
  by_cases second : PaidAt j o (w+jump) (w+jump+L)
  · exact ⟨w+jump,⟨le_self_add,add_le_add_right le_self_add _⟩,second⟩
  refine ⟨w+(jump+jump),⟨le_self_add,le_rfl⟩,?_⟩
  by_contra third
  obtain ⟨x₁,s₁,t₁,h₁,e₁⟩ := exceptional first
  obtain ⟨x₂,s₂,t₂,h₂,e₂⟩ := exceptional second
  obtain ⟨x₃,s₃,t₃,h₃,e₃⟩ := exceptional third
  have lo₂ := h₂.1
  have lo₃ := h₃.1
  have hi₁ := h₁.2
  have hi₂ := h₂.2
  have hi₃ := h₃.2
  have out₁ := e₁.after
  have out₂ := e₂.after
  have ut := h₁.1.trans e₁.before.le
  refine Centre.thrice init e₁ e₂ e₃ ?_ ?_ ?_
    (Break.pitch_guard dry (start.trans ut) (hi₃.trans done))
  · rify at hi₁ out₁ lo₂ gap ⊢;linarith only [hi₁,out₁,lo₂,gap]
  · rify at hi₂ out₂ lo₃ gap ⊢;linarith only [hi₂,out₂,lo₃,gap]
  rify at hi₃ ut room ⊢;linarith only [hi₃,ut,room]
end
end Gacs.Paper.Frontier.Cradle.Glass.Home
