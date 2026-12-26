module

public import Soundings23.AllRelight23
public import Estuary23.Result
public import Gacs.Paper.Frontier.DuetAnchor
public import Survey23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3600000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x : ℤ}
  {s t u v a b z T : Time}

open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
set_option exponentiation.threshold 6000

variable {c : Time}

/-- The late tail cannot avoid a high observation for a whole upper
period with the island wake charged at the beginning of the interval. -/
theorem ascentFromTail (p : j.RecoveryWindow) (first : captures j.r j.h p.y p.u)
    (recovery : p.recovery)
    (start : p.u ≤ a)
    (hi : p.v+10000000000000000000000000000000*halfRead j.s = a+j.s.next.high)
    (dry : j.clearBand p.y a p.v)
    (after : ∀ r, p.impact r → r ≤ p.v+3*j.s.high → r+60000000*j.s.high < a) :
    Nonempty (Six.Schedule p) := by
  have room := Assembly.receiver.room g
  have big : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  suffices ∃ i t, Ascent p i t by
    obtain ⟨i,t,asc⟩ := this
    exact Six.schedule asc big
  apply climb p big first _ recovery
  intro i core paid
  by_contra! low
  let w := a+j.s.high
  have late : w ≤ clockDate j.s a (bridgeLimit j.s) :=
    add_le_add_right (le_mul_of_one_le_left zero_le
      (by exact_mod_cast (show 1 ≤ bridgeLimit j.s by
        have := (stages j.s).1; unfold bridgeLimit;omega))) _
  have price := passage_clock j.s room a p.v hi
  rw [← clockDate_add,← clockDate_add,Nat.cast_one,one_mul] at price
  have len : w+j.s.high ≤ p.v := (add_le_add_left late _).trans (le_self_add.trans price)
  have live (t : Time) (date : t ∈ Set.Icc w p.v) : members j.r j.h p.y t := by
    have span : t ∈ Set.Icc p.u p.v := ⟨start.trans (le_self_add.trans date.1),date.2⟩
    by_contra lost
    obtain ⟨r,hit,edge,cap⟩ := (paid t span
      (fun q h => low q ⟨h.1,h.2.le.trans date.2⟩)).2.2 fun h => lost (Gacs.Paper.Frontier.rowOn.plain h)
    exact (not_le.mpr (after r hit (edge.trans (add_le_add_left date.2 _)))) (le_self_add.trans (date.1.trans cap))
  have run : j.BodyStrip p.y w p.v i := by
    apply j.body_warm_gate (Gap15.affordable big) dry le_rfl (le_self_add.trans len)
    refine ⟨core.inner.1,core.inner.2,fun u h _ => live u h,?_⟩
    exact fun q h => low q ⟨start.trans (le_self_add.trans h.1),h.2.le⟩
  have on := Nat.lt_of_succ_lt core.inner.2
  have now := (run.before_cut on len le_rfl).1
  have bill := fits_join j.s room
  have bad : p.v+6*j.s.high+10000000000000000000000000000000*halfRead j.s < a+j.s.next.high := by
    apply j.passage_tail_bound room (run.approach_end on late len) (by omega) _
      (j.inside_radius now).le le_self_add
    unfold age
    rw [zero_mul,add_zero]
    exact (Fin.isLt _).le.trans le_self_add
  exact bad.not_ge (hi.ge.trans (add_le_add_left le_self_add _))


end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
