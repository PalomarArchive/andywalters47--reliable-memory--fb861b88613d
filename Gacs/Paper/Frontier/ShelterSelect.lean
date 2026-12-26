module

public import Gacs.Paper.Frontier.ShelterSixProcess

/-! The execution selector chooses between the two certified
passes and uses their actual switch dates. The inbox dates and
the choice of pass cannot influence publication or service. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}

def alternative (skip : Fin 3) (other : Bool) : Fin 3 :=
  if other then skip+1 else skip+2

theorem different (skip : Fin 3) (other : Bool) : alternative skip other ≠ skip := by
  revert other skip
  decide

/-- Keep the actual protected band with its witness. The next
obligation must describe the tape of these exact launches. -/
structure Record (e : j.Task) (r : Fin 3) extends Flight j e.x e.a e.u e.v r

/-- The same surviving core and the actual dates for each executable
Compute pass must be retained for all six windows. -/
def fitsSix (e : j.Task) (s : Six.Schedule (completed e).window)
    (r : Fin 3) (p : Record e r) : Prop :=
  p.i = s.pivot ∧ p.a = s.ca r ∧ p.b = s.cb r ∧ ¬risk (completed e).window (s.ca r) (s.cb r)

def Six.ReadGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    (s : Six.Schedule (completed e).window),
    ∃ skip : Fin 3, ∀ r, r ≠ skip → ∃ p : Record e r, fitsSix e s r p

def Six.SnapGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    (s : Six.Schedule (completed e).window),
    ∃ snap ∈ Set.Icc e.u e.v, members j.r j.h e.x snap ∧
      ¬risk (completed e).window snap snap ∧
      s.pb 2 < snap ∧
      ∀ i < j.s.Q, Six.untilEnd j.s 2 < heightAt j e.x i snap ∧
        heightAt j e.x i snap ≤ Six.untilEnd j.s 2 + 61*j.s.Q

theorem Six.records : Six.ReadGoal := by
  intro g j e s
  let q := (completed e).window
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  obtain ⟨bad,both⟩ := Twenty.good_two j.r j.h q.guarded s.earlier
  refine ⟨bad,?_⟩
  intro r ne
  have dry : ¬risk q (s.ca r) (s.cb r) := by
    rintro ⟨w,hit,left,right⟩
    exact Set.disjoint_left.mp (both r ne) (show w ∈ Six.padded j.s (s.ca r) (s.cb r) from ⟨left,right⟩) hit
  have band := s.compute r
  obtain ⟨strip,_,clear⟩ := Gate.sound s.above room band.left band.right band.order dry
  obtain ⟨passage,edge⟩ := Interval.launch (o:=q.y) room s.above.core
    band.left.age band.right.age band.order strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=q.y) passage edge
  exact ⟨⟨⟨s.pivot,s.above.core,s.ca r,s.cb r,
    ⟨band.left.lo.le,band.order,band.right.hi.le.trans s.above.date.2⟩,
    band.left.age,band.right.age,p,cut,clear⟩⟩,rfl,rfl,rfl,dry⟩

def itinerary (e : j.Task) (run : GTargets.actual) (init : j.startBirth) :=
  Classical.choice (Six.six g e run init)

def skip (e : j.Task) (run : GTargets.actual) (init : j.startBirth) : Fin 3 :=
  (Six.records g e (itinerary e run init)).choose

def read (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (other : Bool) :
    Record e (alternative (skip e run init) other) :=
  ((Six.records g e (itinerary e run init)).choose_spec _ (different _ other)).choose

theorem scheduled (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (other : Bool) :
    fitsSix e (itinerary e run init) _ (read e run init other) :=
  ((Six.records g e (itinerary e run init)).choose_spec _ (different _ other)).choose_spec

#print axioms scheduled

def select (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (q : Choice) : Slice :=
  let p := (read e run init q.other).run
  ⟨fun x => p.boot x.toNat,p.stop,q.notice,q.tag⟩

theorem delivered (run : GTargets.actual) (init : j.startBirth) (q : Choice) :
    localCalls g e (select e run init q) ∧ paid g e (select e run init q) := by
  let w := read e run init q.other
  exact (enact w.run w.within.1 w.within.2.2 w.ends).2.2 q.notice q.tag

theorem select_ok : SelectionGoal :=
  fun _ _ e run init => ⟨select e run init, fun q =>
    ⟨(delivered run init q (e:=e)).1,(delivered run init q (e:=e)).2,rfl,rfl⟩⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter


