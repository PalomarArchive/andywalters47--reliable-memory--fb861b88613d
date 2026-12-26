module

public import Gacs.Paper.S17.FinalPatch
public import Gacs.Paper.S17.Lend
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

/-! §17.2. The existing Watch-depth and freeze pulses suffice for both correction shoulders. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


namespace Duel
variable (q : Duel j x k a b)
include q

/-- A true marked arm has the controller's requested sign at
each of its first 21 positions once the old marks have expired. -/
theorem marked_at (r : Bool) (le : n ≤ 20) (late : a+2772*j.s.high ≤ t) (stop : t ≤ b) :
    let z := (signal j x k r n t).center
    points z.frozen r ∧ z.raise = resolve j x k a r := by
  have due : reaches j.M a n ≤ t :=
    (settle_bound _ _ _ (lt_of_le_of_lt le (by decide))).trans late
  exact (arrival (q.measured_front r) _ le t due stop).1

/-- All interior sibling links satisfy the full frame needed
to observe the rear, in either direction. -/
theorem paired_back (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) :
    Matched (signal j x k r n t).center.toCell
      ((signal j x k r n t).side (!r)).toCell (!r) := by
  rw [(q.rear r le h).2]
  have first := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have second := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2
  exact j.open_match ((q.life _ first).live t h) ((q.life _ second).live t h)
    (q.arm r (by omega : n < 44) h).2

/-- Every arm member past the first is tested and braced on both sides. -/
theorem arm_braced (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) :
    member j.A (pointAt j x k r (n+1)) t ∧ guard j.A.M j.A.h (pointAt j x k r (n+1)) t true ∧
      braced (neighborsAt j.A (pointAt j x k r (n+1)) t) := by
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2
  have far := Nat.lt_of_succ_lt (q.inside r (by omega : n+2 ≤ 44)).2
  have near₀ := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have run := q.life _ on
  obtain ⟨eq,link⟩ := q.arm (n:=n) r (by omega) h
  obtain ⟨eq₁,link₁⟩ := q.arm (n:=n+1) r (by omega) h
  have back : Gap15.near j.A (pointAt j x k r (n+1)) (!(!r)) = pointAt j x k r n := by
    have z := Gap15.back_site j.A (pointAt j x k r n) (!r)
    rw [eq] at z
    exact z
  have test := run.tests t h
  refine ⟨run.live t h,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !r
  · rw [way]
    refine .inl ⟨?_,by rw [eq₁]; exact (q.life _ far).live t h⟩
    unfold Gap15.neighborsAt
    rw [eq₁]
    exact link₁
  have way' : side = !(!r) := by cases side <;> cases r <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact (q.life _ near₀).live t h⟩
  unfold Gap15.neighborsAt
  rw [back]
  exact Thirteen.swap _ _ _ link

/-- From the second upper period on, no such arm member announces its own death. -/
theorem arm_awake (r : Bool) (le : n ≤ 42) (late : a+2*j.s.high ≤ t) (stop : t ≤ b) :
    (j.A.F (j.A.h (pointAt j x k r (n+1)) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.arm_braced r le ⟨lo,hi.trans stop⟩) late le_rfl

/-- Watch-depth has seen its actual neighboring member, even if
both neighboring counters started from their damaged minima. -/
theorem back_depth (r : Bool) (le : n ≤ 42)
    (late : a+4*j.s.high ≤ t) (stop : t ≤ b) :
    1 < ((j.readControl (pointAt j x k r n) t).center.2.depth (!r)).val := by
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have late' : a+2*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  have run := (q.life _ on).during le_self_add (le_self_add.trans late') stop
  obtain ⟨u,au,ut,_,out⟩ := run.latest late'
  have time : u ∈ Set.Icc a b := ⟨le_self_add.trans au,ut.le.trans stop⟩
  have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
  have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
    run.live t ⟨le_self_add.trans late',le_rfl⟩
  have awake := q.arm_awake r le au (ut.le.trans stop)
  change 1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
  refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
  refine depth_recovers _ _ ⟨⟨(q.rear r le time).1,not_end (q.paired_back r le time)⟩,?_⟩
  have next := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2
  have eq := (q.arm (n:=n) r (by omega) time).1
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) u := by
    rw [eq]
    exact (q.life _ next).live u time
  obtain ⟨_,seen⟩ := j.contact_at (x:=pointAt j x k r n) (r:= !r) ((q.life _ on).live u time)
    peer ((q.life _ on).tests u time)
  change ((j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u)
    (pointAt j x k r n)))).side (!r)).2.death.dying = false
  rw [seen,eq]
  exact awake
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
