module

public import Exit21.Pin
public import Exit21.Cohort
public import Fork21.Result

/-! Every eligible interval after a physical loss has an exceptional
departure or the earlier commanded retirement already occurred. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c r u v w : Time} {e : j.New}

theorem paid_if_no_exit (none : ¬ExitIn j o w)
    (date : u ∈ Set.Icc w (w+terminalSpan j.s)) (here : belonging j.A o x u) :
    j.PaidExit x u := by
  intro t read gone
  by_contra unpaid
  obtain ⟨ending,doomed⟩ := (Stage.exit_kind (j:=j) (x:=x) (u:=u) here.2 read gone).resolve_right unpaid
  have unusual : j.dieLeft x u ≠ 1 ∨ braced (Seventeen.neighborsAt j.A x u) := by
    by_cases due : j.dieLeft x u = 1
    · exact .inr (Classical.byContradiction fun no => unpaid ⟨due,no⟩)
    exact .inl due
  exact none ⟨x,u,t,date,read,read.before,read.short,here,gone,ending,doomed,unusual⟩

theorem TerminalSuffix.exit (suffix : TerminalSuffix j o r v)
    (gap : GapDates j o r v) (body : Nineteen.cohort j.r j.h o v)
    (lo : rightStart j.s r ≤ w)
    (endAt : w+terminalSpan j.s+32*j.s.high ≤ r+Nineteen.lookback j.s) : ExitIn j o w := by
  by_contra none
  have after : r+halfRead j.s+32*j.s.high+10*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  have floor : 4*j.s.high ≤ w := le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le) (le_add_self.trans lo)
  have ext : Spine.Passage.Chain.PaidBand (g:=g) j o w v := by
    refine ⟨(Damage.checked_from suffix.clean).later after,body,floor,?_,
      le_self_add.trans (endAt.trans gap.finish),?_⟩
    · exact fun t date => suffix.stock t ⟨lo.trans date.1,date.2⟩
    exact fun _ date _ here => paid_if_no_exit none date here
  obtain ⟨t,early,late,cohorts⟩ := ext.cohort
  have through := gap.finish
  rw [two_halves,←add_assoc] at endAt through
  have clear : HalfClean j o r (r+halfRead j.s) := by
    refine ⟨.inr rfl,?_⟩
    intro y site p first last
    exact suffix.clean y site p first (last.trans (add_le_add_left (tsub_le_self.trans through) _))
  have high : t ≤ w+terminalSpan j.s := le_self_add.trans (late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3000000000000:Time) ≤ 3014000000000)
      zero_le) _))
  have inside : InteriorDate j.s (r+halfRead j.s) t :=
    ⟨lo.trans (le_self_add.trans early),(add_le_add_left high _).trans endAt⟩
  exact gap.missing clear t inside (cohorts t ⟨le_rfl,le_self_add⟩)

theorem LastStamp.exits (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (cr : c ≤ r) (gap : GapDates j e.x r e.v) :
    RetirementHit j e.x c r e.v ∨ ExitSuffix j e.x r e.v := by
  rcases LastStamp.damage init spent last cr gap with high|suffix
  · exact .inl high
  have now := e.cap.1.2.2
  exact .inr ⟨suffix,fun _ => suffix.exit gap now⟩

theorem exit_fork : ExitGoal := by
  intro g j init _ e _ _ _ _ spent _ _ _ _ c last _ r cr gap
  exact LastStamp.exits init spent last cr gap

theorem restore_exit : ExitRest → ForkRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork
    (exit_fork g j init seen e ord old renewed fresh spent noEarly dry window fork)

theorem exit_result : ExitCheck := ⟨exit_fork,restore_exit⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
