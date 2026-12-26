module

public import Finish.Period
public import Wait.RowFlag
public import Wait.AllThree
public import Gacs.Paper.Frontier.ShelterObserved

/-! CLAUDE_1, 23 December 2026. §§19.6–11, 20.2. Every undamaged pass of the period read the same input as the
selected one, and that input is the argument written into `finishIsland`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {q : j.RecoveryWindow} {k : Fin 3}

theorem three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

/-- **Two undamaged passes read what a given undamaged pass read.** -/
theorem agree (s : Six.Schedule q) (p : Record q k) (fit : fitsSix q s k p) :
    ∃ m : Fin 3, ∀ r, r ≠ m → ∃ f : Record q r, fitsSix q s r f ∧ f.vote.arg = p.vote.arg := by
  have tags := tags_stay s
  have pick (r : Fin 3) (m : Fin 3) (x : ∀ r, r ≠ m → ¬risk q (s.ca r) (s.cb r)) (ne : r ≠ m) :=
    record_at s (x r ne)
  have room := Deposit.size_ok g j
  rcases where_struck s with calm|calm|hit
  · have d0 : ¬risk q (s.ca 0) (s.cb 0) := fun h => calm (risk_sub le_rfl
      ((step_before s (by decide : (0:Fin 3) < 1)).le.trans (s.compute 1).order.le) h)
    have d1 : ¬risk q (s.ca 1) (s.cb 1) := fun h => calm (risk_sub
      ((s.compute 0).order.le.trans (step_before s (by decide : (0:Fin 3) < 1)).le) le_rfl h)
    obtain ⟨x,hx⟩ := record_at s d0
    obtain ⟨y,hy⟩ := record_at s d1
    have xy : y.vote.arg = x.vote.arg := calm_arg hx hy (by decide) calm
    refine ⟨2,fun r ne => ?_⟩
    have split := three k
    have case : r = 0 ∨ r = 1 := by revert ne; revert r; decide
    rcases split with rfl|rfl|rfl
    · rcases case with rfl|rfl
      · exact ⟨p,fit,rfl⟩
      exact ⟨y,hy,calm_arg fit hy (by decide) calm⟩
    · rcases case with rfl|rfl
      · exact ⟨x,hx,(calm_arg hx fit (by decide) calm).symm⟩
      exact ⟨p,fit,rfl⟩
    have all := all_equal hx hy fit (by
      intro r
      have : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
      rcases this with rfl|rfl|rfl
      exacts [d0,d1,fit.2.2.2])
    rcases case with rfl|rfl
    · exact ⟨x,hx,all.2.symm⟩
    exact ⟨y,hy,all.1.trans all.2.symm⟩
  · have d1 : ¬risk q (s.ca 1) (s.cb 1) := fun h => calm (risk_sub le_rfl
      ((step_before s (by decide : (1:Fin 3) < 2)).le.trans (s.compute 2).order.le) h)
    have d2 : ¬risk q (s.ca 2) (s.cb 2) := fun h => calm (risk_sub
      ((s.compute 1).order.le.trans (step_before s (by decide : (1:Fin 3) < 2)).le) le_rfl h)
    obtain ⟨x,hx⟩ := record_at s d1
    obtain ⟨y,hy⟩ := record_at s d2
    refine ⟨0,fun r ne => ?_⟩
    have split := three k
    have case : r = 1 ∨ r = 2 := by revert ne; revert r; decide
    rcases split with rfl|rfl|rfl
    · have all := all_equal fit hx hy (by
        intro r
        have : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
        rcases this with rfl|rfl|rfl
        exacts [fit.2.2.2,d1,d2])
      rcases case with rfl|rfl
      · exact ⟨x,hx,all.1⟩
      exact ⟨y,hy,all.2⟩
    · rcases case with rfl|rfl
      · exact ⟨p,fit,rfl⟩
      exact ⟨y,hy,calm_arg fit hy (by decide) calm⟩
    rcases case with rfl|rfl
    · exact ⟨x,hx,(calm_arg hx fit (by decide) calm).symm⟩
    exact ⟨p,fit,rfl⟩
  have d0 : ¬risk q (s.ca 0) (s.cb 0) := fun h =>
    Shelter.single s.above room (s.compute 0) (s.compute 1) (by decide) h hit
  have d2 : ¬risk q (s.ca 2) (s.cb 2) := fun h =>
    Shelter.single s.above room (s.compute 1) (s.compute 2) (by decide) hit h
  obtain ⟨x,hx⟩ := record_at s d0
  obtain ⟨y,hy⟩ := record_at s d2
  refine ⟨1,fun r ne => ?_⟩
  have split := three k
  have case : r = 0 ∨ r = 2 := by revert ne; revert r; decide
  rcases split with rfl|rfl|rfl
  · rcases case with rfl|rfl
    · exact ⟨p,fit,rfl⟩
    exact ⟨y,hy,first_arg fit hy (tags hit p y fit hy)⟩
  · exact (fit.2.2.2 hit).elim
  rcases case with rfl|rfl
  · exact ⟨x,hx,(first_arg hx fit (tags hit x p hx fit)).symm⟩
  exact ⟨p,fit,rfl⟩

/-- Every undamaged pass has the opening word as its home. -/
theorem homes (init : j.startBirth) (cap : captures j.r j.h q.y q.u) (s : Six.Schedule q)
    (top : s.summit ≤ q.u+2*j.s.next.high) {r : Fin 3} (f : Record q r) (fit : fitsSix q s r f) :
    f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h q.y q.u) := by
  refine home init cap s le_rfl top ?_ f fit
  intro late prior
  have strike := late
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,⟨after,y,hit⟩,limit⟩ := strike
  have wet : Struck q y t := ⟨after,limit.trans (add_le_add_left
    ((s.compute 0).right.hi.le.trans top) _),hit⟩
  exact born init wet s cap late prior

/-- Every undamaged pass shows an occupied opening word as the decoder shows it. -/
theorem centers (init : j.startBirth) (cap : captures j.r j.h q.y q.u) (s : Six.Schedule q)
    (top : s.summit ≤ q.u+2*j.s.next.high) {r : Fin 3} (f : Record q r) (fit : fitsSix q s r f)
    (old : (fromRow j.r j.h q.y q.u).2.1.kind ≠ .vac) : f.vote.arg.center = fromRow j.r j.h q.y q.u :=
  vote_center fit cap (homes init cap s top f fit) old

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- The selected pass as a record of the period's window. -/
def chosen (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (o : Bool) :
    Duet.Any.Record (completed e).window (alternative (skip e run init) o) := ⟨(read e run init o).toFlight⟩

theorem chosen_fits (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (o : Bool) :
    Duet.Any.fitsSix (completed e).window (itinerary e run init) _ (chosen e run init o) :=
  scheduled e run init o

/-- **The argument in `finishIsland` is what the selected pass read.** -/
theorem chosen_arg (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (o : Bool) :
    (chosen e run init o).vote.arg = arg g e (select e run init (Shelter.picked e run init o)) := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have fit := chosen_fits e run init o
  have home : (chosen e run init o).home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u) :=
    Duet.Any.homes (q:=(completed e).window) init cap (itinerary e run init)
      ((itinerary e run init).above.date.2.trans (soon_ends e)) _ fit
  have side := (readInputs g e run init o).2.1
  have pins : (chosen e run init o).vote.pin =
      Shelter.pin g e (select e run init (Shelter.picked e run init o)) := by
    funext d
    obtain ⟨l,m,x⟩ := Loading.Adj.locations (s:=j.s)
    let p := read e run init o
    have atDate (z : ℕ) (inside : z < j.s.Q) :
        clip g e ((select e run init (Shelter.picked e run init o)).tag d z) = (p.run.boot z:Time) := by
      have span := p.run.launch z inside
      have start : e.u ≤ (p.run.boot z:Time) :=
        p.within.1.trans (le_self_add.trans span.warm.le)
      have endAt := span.ends.trans p.within.2.2
      change min e.v (max e.u (p.run.boot z:Time)) = _
      rw [max_eq_right start,min_eq_right endAt]
    unfold Shelter.pin
    dsimp only
    rw [atDate _ l,atDate _ m,atDate _ x]
    rfl
  have hue : rowHue j e.x (chosen e run init o).vote.a = rowHue j e.x e.u := pass_hue init (read e run init o) fit
  refine congrArg₂ Upper.dress hue ?_
  change (⟨(chosen e run init o).home,_,(chosen e run init o).vote.pin⟩ : Ten.Input j.U.S) = _
  rw [home,pins]
  refine congrArg (fun f => (⟨_,f,_⟩ : Ten.Input j.U.S)) ?_
  funext d
  exact (side d).symm

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.agree
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.chosen_arg
