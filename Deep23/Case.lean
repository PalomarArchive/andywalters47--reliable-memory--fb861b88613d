module

public import Deep23.Strip

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

set_option maxHeartbeats 2400000
set_option maxRecDepth 4400

theorem deep_case : DeepCase := by
  intro g j init clock finish e survey r quarter far
  have seed := Deep.prepared far
  rcases Deep.longPrice clock finish survey quarter seed with answer|paid
  · exact .inl answer
  right
  obtain ⟨t,lower,stop,strip⟩ := Deep.terminal init paid
  have pos := Thrust.positive j
  have room : r.z+1300*halfRead j.s+4*Thrust.length j.s ≤ t := by
    unfold Thrust.length
    rify at lower pos ⊢;linarith only [lower,pos]
  obtain ⟨a,lo,hi,entry,heat⟩ := strip.peak le_rfl room
  have before : a ≤ r.T := by
    unfold Thrust.length at hi room
    rify at hi room pos stop ⊢;linarith only [hi,room,pos,stop]
  refine Deep.lastAge seed ?_ ?_ before entry heat
  · exact (add_le_add_left le_self_add _).trans lo
  unfold Thrust.length at hi
  rify at hi pos ⊢;linarith only [hi,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass
