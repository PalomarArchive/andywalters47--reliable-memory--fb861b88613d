module

public import Centre22.TwoExit
public import Crest23.Mark

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Centre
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

/-- Three separate unpaid exits need three sites, but there are only two. The site used twice would carry a
late mark back through its own earlier loss. -/
theorem thrice {z : ℤ} {a₁ b₁ a₂ b₂ a₃ b₃ : Time} (init : j.startBirth)
    (e₁ : ExceptionalExit j o x a₁ b₁) (e₂ : ExceptionalExit j o y a₂ b₂)
    (e₃ : ExceptionalExit j o z a₃ b₃) (h₁ : b₁ ≤ a₂) (h₂ : b₂ ≤ a₃)
    (late : a₃ ≤ b₁+200000000000000*j.s.high) (safe : j.pitchGuard o b₁ a₃) : False := by
  obtain ⟨i₁,l₁,m₁⟩ := central e₁
  obtain ⟨i₂,l₂,m₂⟩ := central e₂
  obtain ⟨i₃,l₃,m₃⟩ := central e₃
  simp only [Finset.mem_insert,Finset.mem_singleton] at m₁ m₂ m₃
  have width := stockWidth j
  have back {i : ℕ} {p q s t : Time} (one : Debit.Loss j o i p q) (two : Debit.Loss j o i s t)
      (qs : q ≤ s) (lo : b₁ ≤ q) (hi : s ≤ a₃) : False := by
    obtain ⟨_,_,old⟩ := (Recall.from_loss two).shortOrigin init (by omega)
      (hi.trans (late.trans (add_le_add_left lo _))) qs
      (fun r d => safe i one.site r ⟨lo.trans d.1,d.2.trans hi⟩)
    exact one.gone old.home.2
  have pair : i₂ = i₁ ∨ i₃ = i₂ ∨ i₃ = i₁ := by omega
  have inner := e₂.before.le
  rcases pair with h|h|h
  · subst h
    exact back l₁ l₂ h₁ le_rfl (inner.trans h₂)
  · subst h
    exact back l₂ l₃ h₂ (h₁.trans inner) le_rfl
  subst h
  exact back l₁ l₃ (h₁.trans (inner.trans h₂)) le_rfl le_rfl
end
end Gacs.Paper.Frontier.Cradle.Glass.Centre
