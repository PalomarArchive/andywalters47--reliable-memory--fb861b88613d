module

public import Recall22.Shut

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


/-- If not on a completely guarded pitch we start at a real
nonmember. This rules out a reverse with a clipped early input. -/
structure Path (j : MachineStage g) (o x : ℤ) (z w l : Time) : Prop where
  no : ¬MarkedReverse j o z w
  start : z ≤ l
  cost : (∀ p ∈ Set.Icc z (w+100000000000000*j.s.high), Fourteen.guard j.M j.h x p true) ∨
    (w ≤ l ∧ ¬Seventeen.member j.A x l)

structure Mark (j : MachineStage g) (o x : ℤ) (u : Time) (k : ℕ) : Prop where
  home : belonging j.A o x u
  flag : (j.data x u).core.val.doomed = true
  edge : j.s.U ≤ (j.data x u).core.val.age.val+k

theorem from_loss (event : Debit.Loss j o i u v) : Mark j o (pitch j o i) u 1 := by
  refine ⟨event.home,event.flag,?_⟩
  have eq : (j.data (pitch j o i) u).core.val.age.val = j.s.U-1 := event.ending.1
  omega

theorem Mark.change (m : Mark j o x v k) (eq : j.h x u = j.h x v) (count : k ≤ n) :
    Mark j o x u n := by
  have same : j.data x u = j.data x v := congrArg (fun h => (j.cell h).2) eq
  have origin : Twelve.origin x (j.data x v).core.val.toHead = o := m.home.1
  have state : (j.data x v).kind = .member := m.home.2
  refine ⟨⟨?_,?_⟩,by rw [same];exact m.flag,?_⟩
  · change Twelve.origin x (j.data x u).core.val.toHead = o
    rwa [same]
  · change (j.data x u).kind = .member
    rwa [same]
  rw [same]
  exact m.edge.trans (Nat.add_le_add_left count _)

theorem Mark.pull (m : Mark j o x v k) (path : Path j o x z w l)
    (early : l < v) (late : v ≤ w+100000000000000*j.s.high)
    (cap : 2*k < j.s.Q) (read : PhysicalRead j.A x u v) : Mark j o x u (k+1) := by
  have edge := m.edge
  have room : 2*j.s.Q ≤ j.s.U := by
    have eq : j.s.stop + 4*j.s.Q = j.s.U := rfl
    omega
  have high : j.s.U-2*j.s.Q < (j.data x v).core.val.age.val := by omega
  obtain ⟨mem,same,flag,age⟩ := Shut.actual read m.home.2 m.flag high
  have home : belonging j.A o x u := by
    refine ⟨?_,mem⟩
    change x - (j.data x u).core.val.addr.val*j.s.B = o
    rw [same]
    exact m.home.1
  refine ⟨home,flag,?_⟩
  rcases age with upper|rev
  · omega
  have diff : j.h x v ≠ j.h x u := by
    intro eq
    have same : j.data x v = j.data x u := congrArg (fun h => (j.cell h).2) eq
    have stop := rev.2
    have start := rev.1
    rw [same] at stop
    omega
  have sw : switch j.h x v := .inr ⟨j.h x u,⟨u,read.before,
    fun t hu hv => read.held t hu.le hv⟩,diff⟩
  exfalso
  apply path.no
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot m.home
  refine ⟨i,on,u,v,read,sw,home,m.home,flag,m.flag,rev,late,?_⟩
  rcases path.cost with full|⟨low,gone⟩
  · exact .inl ⟨path.start.trans_lt early,full⟩
  right
  refine low.trans (le_of_not_gt fun clipped => gone ?_)
  have eq := read.held l clipped.le early
  change (j.A.F (j.A.h _ l)).kind = .member
  rw [eq]
  exact mem

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
