module

public import Barrier21.Stopped
public import Fork21.Margins
public import Gacs.Paper.Frontier.DuetGermFlip

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

theorem first_gap (last : LastStamp j o c v) (cr : c ≤ r) (gap : GapDates j o r v) :
    ∃ u, FirstGap j o c u v := by
  let P : ℕ → Prop := fun n => c ≤ (n:Time) ∧ GapDates j o n v
  have floor (u : Time) (cu : c ≤ u) (g₀ : GapDates j o u v) : P ⌊u⌋₊ := by
    have early : c ≤ (⌊u⌋₊:Time) := by
      obtain ⟨i,eq⟩ := grid_candidate _ _ _ j.gridline last.stamp.1
      rw [eq] at cu ⊢
      exact Nat.cast_le.mpr ((Nat.le_floor_iff zero_le).mpr cu)
    have high := add_le_add_left (Nat.floor_le (show 0 ≤ u from zero_le)) (Nineteen.lookback j.s:Time)
    refine ⟨early,last.recent.trans (add_le_add_left early _),high.trans g₀.finish,?_⟩
    intro t lo hi stamp
    obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline stamp
    have lt : u < (i:Time) := lt_of_not_ge fun e =>
      lo.not_ge (Nat.cast_le.mpr ((Nat.le_floor_iff zero_le).mpr e))
    exact g₀.gap _ lt (hi.trans_le high) stamp
  have yes : ∃ n, P n := ⟨_,floor r cr gap⟩
  obtain ⟨start,found⟩ := Nat.find_spec yes
  refine ⟨_,found,start,?_⟩
  intro u cu inc
  exact (Nat.cast_le.mpr (Nat.find_min' yes (floor u cu inc))).trans (Nat.floor_le zero_le)

def dryEnd (s : Level) (r : Time) := r+6900000000*s.high
def spreadEnd (s : Level) (b : Time) := b+6000000000*s.high

structure Collapse (j : MachineStage g) (o : ℤ) (c r v l b : Time) : Prop where
  gap : FirstGap j o c r v
  start : l+2*j.s.high = c
  warm : l+2817*j.s.high < b
  date : b ≤ r+60000000*j.s.high
  dry : j.clearBand o l (dryEnd j.s r)
  closed : ColdTerminal j o b

theorem collapse (last : LastStamp j o c v) (gap : FirstGap j o c r v)
    (old : 4*j.s.high < c) (none : ¬ EarlyStrike j o c r) :
    ∃ l b, Collapse j o c r v l b := by
  let f := r+60000000*j.s.high
  have pos := positive j.s
  have clean : Preclear j o c (dryEnd j.s r) := by
    intro y site q start endAt hit
    have low : c < q+8*j.s.high := start.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    refine none ⟨y,q,site,low,?_,hit⟩
    apply endAt.trans
    unfold dryEnd
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have inside : InteriorDate j.s r f :=
    ⟨le_rfl,(add_le_add_left le_self_add _).trans (interior_long j r).le⟩
  have fr := le_self_add.trans inside.2
  have before := fr.trans (half_end gap.toGapDates)
  have fee : f ≤ dryEnd j.s r := add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid : Preclear j o c f :=
    fun y on q lo hi => clean y on q lo (hi.trans (add_le_add_left fee _))
  have reserve : Nineteen.reserve j.s j.L j.h o f := by
    rintro q lo hi ⟨y,site,hit⟩
    have room : c+56000001*j.s.high ≤ f :=
      add_le_add gap.after (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    have first := lt_of_add_lt_add_right (room.trans_lt lo)
    refine paid y ?_ q (first.trans_le le_self_add) hi hit
    rw [Ten.in_I] at site
    simp only [Bool.false_eq_true,ite_false] at site
    unfold Stage.reach
    omega
  have gone : ¬Nineteen.cohort j.r j.h o f := by
    intro row
    obtain ⟨u,uf,near,stamp⟩ :=
      Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl j.ground.tests reserve
    have past : r+j.s.high ≤ f := add_le_add_right
      (le_mul_of_one_le_left zero_le (by norm_num)) _
    have lt : f < r+halfRead j.s :=
      (lt_add_of_pos_right f (show 0 < 32*j.s.high by positivity)).trans_le inside.2
    apply gap.gap u (lt_of_add_lt_add_right (past.trans_lt near)) _ stamp
    rw [two_halves,←add_assoc]
    exact (uf.trans_lt lt).trans_le le_self_add
  obtain ⟨l,h,high,hf⟩ := paid.retire last old (gap.after.trans le_self_add) before gone
  have dry := clean.dry high.start le_rfl
  obtain ⟨b,hb,terminal⟩ := stopped_terminal (j:=j) (Assembly.receiver.room g) high.strip.strip
    high.paid high.high (j.outer_rim (clean.dry high.start fee)) high.retire hf gone
  exact ⟨l,b,gap,high.start,(lateEnough (j:=j) high.paid).trans_le hb.1,hb.2,dry,terminal⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
