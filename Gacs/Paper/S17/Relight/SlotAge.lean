module

public import Finish.Tail
public import Gacs.Paper.S17.Relight.SlotGoal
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

/-! §17.2. Clock safety for all opportunities through the full deadline. -/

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


/-- Number of actual switches on a retained site over the entire
recovery horizon plus the worst initial landing offset. -/
theorem full_grid {s : Level} {S D : Type} {A : Scene s S D} (g : PairGrid A.h x x a b) (r : MemberRun A x a b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) (short : b ≤ a+60000020*A.M.P.upper) :
    g.n ≤ 90000032 := by
  by_contra total
  have k : 90000031+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g r _ k).trans ((g.point k.le).2.1.trans short))
  have pos := A.M.P.pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_zero,
    NNReal.coe_ofNat,NNReal.coe_natCast] at ratio q pos
  norm_num at q
  linarith

namespace Urgent
variable (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- A held exterior retains the required margin up to the true deadline. -/
theorem age_through_budget (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total t b with pre|late
  · have age := q.initial_age ⟨date.1,pre⟩ ext.1
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have all := q.standing cover ext date seen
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
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age (i+1)).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point l).1,(g.point l).2.1⟩).2
      have h := (on_upper m).resolve_right (fun q => lt.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y t k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n at end'
  have start := q.initial_age ⟨ab,le_rfl⟩ ext.1
  have := q.core.size
  omega

/-- A held exterior is not marked in the last 2Q ages up to the true deadline. -/
theorem dry_through_budget (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (mark : (stateRow j.r j.h e.y t k).doomed = true) :
    (stateRow j.r j.h e.y t k).age.val + 2*j.s.Q < j.s.U := by
  have base (w : Time) (h : w ∈ Set.Icc a b) : j.s.Q ≤ tailRoom (stateRow j.r j.h e.y w k) :=
    serene.tail ((q.land.base w h).1.2.2 k ext.1).1.2 (q.initial_age h ext.1)
  have size := q.core.size
  rcases le_total t b with pre|late
  · exact tail_dry (n:=0) (base t ⟨date.1,pre⟩) (show 0 < j.s.Q by omega) mark
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have run : MemberRun j.A y b t := (q.standing cover ext date seen).during ab late le_rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  have cost := j.spent_run run g (fun z => tailRoom z.core.val) tail_paid
  change tailRoom (stateRow j.r j.h e.y b k) ≤ tailRoom (stateRow j.r j.h e.y t k)+g.n at cost
  exact tail_dry (n:=g.n) ((base b ⟨ab,le_rfl⟩).trans cost) (show g.n < j.s.Q by omega) mark
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
