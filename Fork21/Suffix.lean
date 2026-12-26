module

public import Fork21.Spent
public import Loss21.Body
public import Gacs.Paper.Frontier.DuetChainBody

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


theorem fits (j : MachineStage g) (r : Time) :
    rightStart j.s r + terminalSpan j.s + 32*j.s.high ≤ r+Nineteen.lookback j.s := by
  unfold rightStart terminalSpan
  rw [two_halves,←add_assoc,add_assoc,add_assoc,←add_mul,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 60000000+(3014000000000+32) ≤ j.s.Q by have := stockWidth j;omega)) zero_le) _

theorem terminal (gap : GapDates j o r v) (dry : j.clearBand o (r+halfRead j.s+32*j.s.high) v)
    (area : Coverage (g:=g) j o (rightStart j.s r) v)
    (stock : Spent (g:=g) j o (rightStart j.s r) v)
    (body : Nineteen.cohort j.r j.h o v) (lo : rightStart j.s r ≤ w)
    (endAt : w+terminalSpan j.s+32*j.s.high ≤ r+Nineteen.lookback j.s) :
    TerminalIn j o w := by
  by_contra none
  have floor : 4*j.s.high ≤ w := le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le) (le_add_self.trans lo)
  have ext : Spine.Passage.Chain.Extended (g:=g) j o w v := by
    refine ⟨area.later lo,body,floor,?_,le_self_add.trans (endAt.trans gap.finish),?_⟩
    · exact fun t atDate => stock t ⟨lo.trans atDate.1,atDate.2⟩
    intro u date x mem
    have lt : Splice.posAge j x u < j.s.U := (atCell j.A ⟨x,u⟩).age.isLt
    have ne : Splice.posAge j x u ≠ j.s.U-1 := fun eq => none ⟨u,date,x,mem,eq⟩
    omega
  obtain ⟨t,early,late,members⟩ := Spine.Passage.Chain.body ext
  have through := gap.finish
  rw [two_halves,←add_assoc] at endAt through
  have clear : HalfClean j o r (r+halfRead j.s) := by
    refine ⟨.inr rfl,?_⟩
    intro x site p first last
    exact dry x site p first (last.trans (add_le_add_left (tsub_le_self.trans through) _))
  have high : t ≤ w+terminalSpan j.s := le_self_add.trans (late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3000000000000:Time) ≤ 3014000000000)
      zero_le) _))
  have inside : InteriorDate j.s (r+halfRead j.s) t :=
    ⟨lo.trans (le_self_add.trans early),(add_le_add_left high _).trans endAt⟩
  exact gap.missing clear t inside (members t ⟨le_rfl,le_self_add⟩).cohort

theorem suffix (gap : GapDates j o r v) (body : Nineteen.cohort j.r j.h o v)
    (clean : j.clearBand o (r+halfRead j.s+32*j.s.high) v)
    (dry : j.clearBand o d v) (later : SpentAfter j o v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d ≤ z+80*j.s.high) (low : z ≤ r+halfRead j.s)
    (row : Nineteen.cohort j.r j.h o z) : TerminalSuffix j o r v := by
  have start : traceStart j.s d ≤ rightStart j.s r := by
    unfold traceStart rightStart
    have pos := positive j.s
    rify at near low pos ⊢
    linarith only [near,low,pos]
  have area := (checked_from dry).later
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (10:Time) ≤ 200000) zero_le) _).trans start)
  have early := spent_from dry later columns floor eq zd near row
  have stock : Spent (g:=g) j o (rightStart j.s r) v :=
    fun t date => early t ⟨start.trans date.1,date.2⟩
  exact ⟨clean,stock,fits j r,fun _ => terminal gap clean area stock body⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
