module

public import Gacs.Paper.S17.Relight.HoldTip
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

/-! §17.2. The true tips have a one-sided clock estimate under retention. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}


namespace Urgent
variable (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- A surviving exterior pitch supplies a run with the tests. -/
theorem standing_life (cover : e.contained r) (g : flank (j:=j) r k)
    (h : t ∈ Set.Icc a e.v) (seen : e.exterior r a t) :
    MemberRun j.A (Nineteen.place j.s e.y k) a t :=
  ⟨j.ground,h.1,fun _ date => seen _ g _ date,fun _ date =>
    q.tested g.1 (cover _ g.1 g.2).2.1 date.1 (date.2.trans h.2)⟩

/-- A surviving true tip retains the clock margin up to the deadline. -/
theorem tip_bound (f : funded j.s) (out : outer j.s k) (on : k < j.s.Q)
    (all : MemberRun j.A (Nineteen.place j.s e.y k) a t) (short : t ≤ v+60000000*j.s.high) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total t b with pre|late
  · have age := q.initial_age ⟨all.first,pre⟩ on
    omega
  let y := Nineteen.place j.s e.y k
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have h : (age (i+1)).on ≤ (age i).on+1 := by
        by_cases change : j.h y (g.date (i+1)) = j.h y (g.date i)
        · simp only [age,change]
          omega
        obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run l change
        have came := run.live _ ⟨(g.point (Nat.le_of_succ_le l)).1,(g.point (Nat.le_of_succ_le l)).2.1⟩
        have idx := q.still_at f on (all.until (ab.trans (g.point (Nat.le_of_succ_le l)).1) (g.point (Nat.le_of_succ_le l)).2.1)
        change (j.A.F (j.A.h y (g.date i))).addr.val = _ at idx
        unfold member at came
        rw [←eq] at came idx
        have move := Slow.tipForward (j:=j) (j.physical (atTime j.h w) y _ called.called)
          came (run.live _ ⟨(g.point l).1,(g.point l).2.1⟩) out idx
        change (age (i+1)).on ≤ (j.A.F (j.A.h y w)).age.on+1 at move
        rw [eq] at move
        exact move
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y t k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n at end'
  have start := q.initial_age ⟨ab,le_rfl⟩ on
  have := q.core.size
  omega

/-- A surviving true tip retains the clock margin up to the deadline. -/
theorem tip_age (f : funded j.s) (out : outer j.s k) (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.exterior r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U :=
  q.tip_bound f out ext.1 (q.standing_life cover ext date seen) short
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
