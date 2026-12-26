module

public import Harbor23.WingRead23
public import Estuary23.SinglePayment23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.WindowCost Stage.Pending WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1550000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x y : ℤ} {T z c D : Time} {d : Bool}
local notation "A" => Ribbon.receiver305 g

/-- A physical signal in a paid prior period commits both the input and
the output. Still to discharge against the revised executable. -/
def double (j : MachineStage g) (e : j.New) (d : Bool) (o y : ℤ) (T : Time) :=
  ∀ c, 3*j.s.high ≤ c → captures j.r j.h o c →
    j.clearBand o (leadIn j.s c) T → c ≤ T → T ≤ c+j.s.next.high →
    belonging j.A o y T → j.s.process+4*j.s.Q < (j.data y T).core.val.age.val →
    (j.data y T).core.val.growing (!d) = true →
    (j.data y T).core.val.color = e.read.2.1.core.val.color →
    ∀ D, (Range j o c T D ∨
        (c + j.s.next.low ≤ D ∧ Stretch j o (seedAt j.s c) D (j.s.Q/2))) →
      let arg := atMachine A j o (seedAt j.s c) D
      signaled j e d arg.center ∧ (j.U.Tr arg).1.kind ≠ .vac ∧
      ∀ w : j.U.S, w.2 = j.U.Tr arg → signaled j e d w

theorem readBoth (cap : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (dry : j.clearBand o (leadIn j.s c) T) (next : T ≤ c+j.s.next.high)
    (b : Range j o c T D)
    (pair : let arg := atMachine A j o (seedAt j.s c) D;
      signaled j e d arg.center ∧ (j.U.Tr arg).1.kind ≠ .vac ∧
      ∀ w : j.U.S, w.2 = j.U.Tr arg → signaled j e d w) :
    linkedDates j.r j.h o c T ∧
      ∀ t ∈ Set.Icc c T, captures j.r j.h o t → signaled j e d (Wings.word (g:=g) j o t) := by
  let arg := atMachine A j o (seedAt j.s c) D
  have before : seedAt j.s c ≤ c := le_self_add.trans (seed_date cost).le
  rcases b.finish with same|⟨low,big⟩
  · subst D
    constructor
    · intro t date
      have ample : 56000001*j.s.high < (Nineteen.lookback j.s:Time) := by
        have huge := WindowCost.wide_row j.s (b.heard cost).room
        unfold Nineteen.lookback Level.high
        have z := (scales_pos j.s.plan.large j.s.n).2.2
        exact_mod_cast (Nat.mul_lt_mul_of_pos_right (show 56000001 < 2*j.s.Q by omega) z)
      by_cases early : t < c + (Nineteen.lookback j.s:Time)
      · exact ⟨c,le_rfl,date.1,early,cap.1⟩
      have bound := le_of_not_gt early
      have lead : leadIn j.s c ≤ c := tsub_le_self
      have ready := Recall.reserve (g:=g) (j:=j) dry
        ((add_le_add lead ample.le).trans bound) date.2
      have row := (b.run.rows t ⟨before.trans date.1,date.2⟩).cohort
      obtain ⟨z,zt,close,seen⟩ := Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl
        j.ground.tests ready
      have short : j.s.high ≤ (Nineteen.lookback j.s:Time) :=
        (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 56000001)).trans ample.le
      exact ⟨z,(le_of_add_le_add_right ((add_le_add_right short c).trans (bound.trans close.le))),
        zt,close.trans_le (add_le_add_right short z),seen⟩
    intro t date stamp
    have eq := partialCenter A j (b.heard cost) (b.dates cost)
      ⟨before.trans date.1,date.2⟩ stamp pair.1.1
    exact (congrArg (signaled j e d) eq).mp pair.1
  have old : arg.center.2.1.kind ≠ .vac := pair.1.1
  obtain ⟨linked,words⟩ := Wings.wholeRead (g:=g) (j:=j) cap cost big low
    (b.order.trans b.endAt) dry (next.trans le_self_add) arg rfl old pair.2.1
  refine ⟨linked,?_⟩
  intro t date stamp
  rcases words t date stamp with first|second
  · exact (congrArg (signaled j e d) first).mpr pair.1
  exact pair.2.2 _ second
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
