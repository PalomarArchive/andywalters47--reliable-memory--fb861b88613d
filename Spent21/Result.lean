module

public import Spent21.NoConversion
public import Renewal21.Result

/-! A genuine first reading cannot follow this earlier occupied capture.
The remaining print requires neither EarlyCover nor LateOwner as input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


theorem spent_after : SpentGoal := by
  intro g j init seen e rest d p broken z range X base old
  have row := e.cap.1.2.2
  obtain ⟨x,b,src⟩ := broken.source row range.1 range.2 base old
  obtain ⟨a,w,dye,seed,_⟩ := src.datedSource
  have long : w+(j.s.compute:Time)*j.s.low ≤ e.v := by
    by_contra! soon
    apply rest
    refine ⟨p,x,b,src,?_⟩
    rw [←seed.date,add_right_comm w]
    exact add_lt_add_left soon _
  obtain ⟨q,n,stock⟩ := src.lastStock row seed.late
  obtain ⟨c,bc,ct,cap,present⟩ := seed.occupied src init row stock long broken
  have pb := le_self_add.trans src.paid
  apply renewed_exclusion g j init seen e
  exact ⟨d,c,broken.dry,(add_le_add_left le_self_add _).trans
    (broken.paid.trans (pb.trans bc)),ct,cap,
    fun _ date => src.toReturnWindow.noConversion stock pb bc cap.1.2.2 date,.inl present⟩

theorem restore_return : SpentRest → ReturnRest := by
  intro rest g j init seen e ordinary dry renewed cover fresh _
  have spent := spent_after g j init seen e fresh
  exact rest g j init seen e ordinary dry renewed fresh spent (spent.noEarly cover)

theorem stock_result : StockGoal := ⟨spent_after,restore_return⟩

#check ReturnRow.settledCandidate
#check ReturnRow.occupied
#check spent_after
#check restore_return
#print axioms BrokenRow.source
#print axioms FreshSource.lastStock
#print axioms ReturnRow.coverage
#print axioms ReturnRow.sideAge
#print axioms ReturnRow.settledCandidate
#print axioms ReturnRow.occupied
#print axioms ReturnWindow.noConversion
#print axioms SpentAfter.noEarly
#print axioms spent_after
#print axioms restore_return
#print axioms stock_result

end
end Gacs.Paper.Frontier.Cradle.Glass

