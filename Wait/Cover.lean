module

public import Wait.Column
public import Vote.Chosen

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.11–12, 20.2. The joint: two undamaged passes that end with one
computed header, and at most one strike anywhere in the waiting period, leave the voted word for the next
capture. Nothing is asked of the date of the strike or of the marks it leaves. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {a b t u z w snap : Time} {i m n : ℕ}
  {q : j.RecoveryWindow} {scar : Fin 2 → ℕ} {z₀ : Ten.Input j.U.S} {r : Fin 3}

theorem covered (h : Six.Schedule q)
    (away : ∀ p, Twenty.outside scar p → p < Live.Parity.Height.checks j.s+8 →
      ∀ bit, bit < 54*j.s.P → Away oY oV q u (54*j.s.P*p+bit)) : Any.Covered h scar := by
  let A := Ribbon.receiver305 g
  intro p out d a b ua ab last dry
  have ok := away p.val out p.isLt d.val (d.isLt.trans_eq (Height.width j.s A.scale))
  have band := fun v l => Curtain.stand h.above (Stage.Pending.room_of_width j.s A.margins.smallGap)
    ok.mid ok.clean ua ab dry (v:=v) l
  obtain ⟨life,free⟩ := Stage.patch_ready (ok.mid.smaller (by decide))
    (ok.clean.sub (by decide) ua h.above.date.2) ((le_self_add.trans ab).trans last.le)
    (fun v l => (band v l).1)
  exact ⟨life,fun v l => (band v ⟨l.1,l.2.le⟩).2 l.2,free⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.covered
