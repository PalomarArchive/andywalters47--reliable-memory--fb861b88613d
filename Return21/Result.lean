module

public import Return21.Letters
public import Return21.Owner
public import Gacs.Paper.Frontier.RainGlassIncoming

/-! The installed scalar reader recovers the actual fresh letter.
Only outside this strict Compute window is the original print still due. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k : ℕ} {dye : Bool}


theorem fresh_print : FreshPrint := by
  intro g j init _ e fresh scar fits
  obtain ⟨p,x,b,source,limit⟩ := fresh
  obtain ⟨a,w,d,seed,_⟩ := source.datedSource
  have soon : e.v < w+(j.s.compute:Time)*j.s.low := by
    rw [←seed.date,add_right_comm w] at limit
    exact lt_of_add_lt_add_right limit
  have full := seed.letters source e.cap.1.2.2 soon
  have ink : Duet.Letters (g:=g) j e.x e.v (inkAt j e.x w) scar :=
    fun f away k => full f (fun l => (fits e.v le_self_add).1 ▸ away 0) k
  have near : b ≤ a+1300*halfRead j.s := by
    rw [seed.quote,mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have span : w ≤ a+reachSpan j.s := by
    refine (le_self_add.trans seed.date.le).trans (near.trans ?_)
    unfold reachSpan
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have survey := seed.window.survey seed.stop
    (seed.start.trans ((le_self_add.trans seed.past.le).trans le_self_add)) seed.floor span
  refine from_vote source.owner seed.ready near seed.stop ?_ ink
  intro i on
  obtain ⟨c,reads⟩ := survey.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  exact ⟨(seed.voted i on).1.1,c,reads,span⟩

theorem restore_cover : ReturnRest → CoverRest := by
  intro rest g j init seen e ordinary dry renewed cover
  by_cases fresh : FreshReturn j e.x e.v
  · exact fresh_print g j init seen e fresh
  exact rest g j init seen e ordinary dry renewed cover fresh
    (cover.last_owner e.cap.1.2.2 fresh)

theorem return_result : ReturnGoal := ⟨fresh_print,restore_cover⟩

#check FreshSource.datedSource
#check FreshReturn.letters
#check fresh_print
#check restore_cover
#print axioms FreshSource.datedSource
#print axioms ReturnRow.execute
#print axioms FreshSource.noRelapse
#print axioms ReturnRow.edition
#print axioms ReturnRow.letters
#print axioms FreshReturn.letters
#print axioms EarlyCover.last_owner
#print axioms fresh_print
#print axioms restore_cover
#print axioms return_result

end
end Gacs.Paper.Frontier.Cradle.Glass

