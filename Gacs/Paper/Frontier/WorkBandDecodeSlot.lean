module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandPresented
public import Gacs.Paper.Frontier.WorkBandCleanJoin
public import Gacs.Paper.Frontier.WorkBandJobs
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §19.5. Slot obligation for the literal program. Require physical data at the appointed age, compared with an explicit function of the recorded input banks. Derive the clean input, pins and home agreement on every observed stretch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

/-- Every pair of passes must contain one fully served pass. Its three
decoder jobs run on both received stripes and the home stripe. The jobs
must be evidenced on the actual strip, including the send windows. -/
def DecodeSlot :=
  ∀ o w t, Entry j o w → 3*j.s.high ≤ w → w ≤ t →
    Stretch j o (seedAt j.s w) t (j.s.Q/2) →
    seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t →
    ∀ l r : Fin 3, l ≠ r →
      jobsAt (Ribbon.receiver305 goal) j o (seedAt j.s w) t l ∨
      jobsAt (Ribbon.receiver305 goal) j o (seedAt j.s w) t r

theorem DecodeSlot.present (slot : DecodeSlot goal j) (o : ℤ) (w t : Time)
    (entry : Entry j o w) (early : 3*j.s.high ≤ w) (before : w ≤ t)
    (b : Stretch j o (seedAt j.s w) t (j.s.Q/2))
    (paid : seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t) :
    loaded goal j o w t (atMachine (Ribbon.receiver305 goal) j o (seedAt j.s w) t) := by
  let a := Ribbon.receiver305 goal
  refine ⟨⟨?_,fun _ => rfl⟩,machineClean a j,
    machineHome a j b ⟨le_self_add.trans (seed_date early).le,before⟩ entry.1 entry.2.2⟩
  intro l r different
  exact (slot o w t entry early before b paid l r different).imp
    (useJob a j b) (useJob a j b)

theorem DecodeSlot.delivery (slot : DecodeSlot goal j) : Delivery goal j :=
  fun o w t h l r b p => ⟨_,slot.present goal j o w t h l r b p⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
