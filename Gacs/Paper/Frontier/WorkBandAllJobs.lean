module

public import Gacs.Paper.Frontier.WorkBandNamedReader

/-! §19.5. All nine reader jobs are carried out on one installation. The registers of a later pass need agree with the first physical capture only after decoding. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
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


open Live.Recover
open scoped Control
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

include b

theorem machineDates : Serving.Dates j o lo hi (moment a j o lo hi) :=
  ⟨fun _ site _ below within =>
    let z := Recheck.cross a j b site below within
    ⟨z.date,z.atAge,z.rose⟩⟩

theorem suppliedSlot (r : Fin 3) : jobsAt a j o lo hi r := by
  intro y
  have dates := machineDates a j b
  have lower := (jobSpan a j r y).1
  have upper := (jobDates a j b.room r y).2.2
  refine ⟨Serving.trace j o (moment a j o lo hi) (jobBegin j.s r y),0,?_,
    playsAt a j (Serving.fullDeck b) dates r y lower upper,fun i _ => atSend a j (Serving.fullDeck b) dates r y i lower upper⟩
  unfold tied
  rw [Serving.trace,Nat.mul_zero,Nat.add_zero, Legal.prior a j b dates r y]
  apply tiedRaw.represented
  intro i lane bit
  have on := Post.fits a.scale bit
  rw [Serving.snap,ite_eq_left (railOwned y lane),rawAt,ite_eq_left on]
  rfl

theorem actualFeeds : Two j o lo hi (atMachine a j o lo hi) :=
  ⟨fun l _ _ => .inl (useJob a j b (suppliedSlot a j b l)),fun _ => rfl⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
