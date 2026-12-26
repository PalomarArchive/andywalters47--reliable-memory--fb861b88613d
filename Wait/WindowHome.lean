module

public import Wait.WindowPrior
public import Wait.Reread

/-! CLAUDE_1, 22 December 2026. §§18.3, 19.6, 20.2. In a repeated read every surviving launch of
the first period takes the old letter as its home input. The one history not settled here is a
strike soon after the first reading of a colony with no earlier commitment. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
open Seventeen.Locus Gap15 Cradle.Splice
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {t w z : Time} {y : ℤ}

/-- A full high row inside the window supplies all six dated bands, and they end before it. -/
theorem plan (init : j.startBirth) (cap : captures j.r j.h e.y e.u) (uz : e.u ≤ z) (zv : z ≤ e.v)
    (row : members j.r j.h e.y z) (high : highRow j.r j.h e.y z) :
    ∃ s : Six.Schedule e, s.summit ≤ z := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  obtain ⟨i,t,a⟩ := climb e room cap
    (fun _ core _ => ⟨z,⟨uz,zv⟩,core.late row high⟩) (@GTargets.every_window g j init e)
  obtain ⟨s⟩ := Six.schedule a room
  refine ⟨s,?_⟩
  by_contra! early
  exact s.above.core.late row high (s.above.young z ⟨uz,early⟩).below

/-- What a first reading must supply when nothing was committed before it. -/
def Born (e : j.RecoveryWindow) (s : Six.Schedule e) : Prop :=
  ¬NotEarly e s → ¬Prior e → ∃ scar, Shield e s scar ∧
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e)

/-- Every intact launch reads the letter captured at the start, with no switch at the end. -/
theorem home (init : j.startBirth) (cap : captures j.r j.h e.y e.u)
    (s : Six.Schedule e) (top : s.summit ≤ z)
    (soon : z ≤ e.u+2*j.s.next.high) (born : Born e s)
    {r : Fin 3} (p : Record e r) (ok : fitsSix e s r p) : p.home =
      Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u) := by
  by_cases late : NotEarly e s
  · exact homeWithoutEarly g s p cap ok late
  have strike := late
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,⟨after,y,hit⟩,limit⟩ := strike
  have wet : Struck e y t := ⟨after,limit.trans (add_le_add_left
    (((s.compute 0).right.hi.le.trans top).trans soon) _),hit⟩
  obtain ⟨scar,shield,code⟩ : ∃ scar, Shield e s scar ∧
      conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e) := by
    by_cases prior : Prior e
    · exact existing init wet s cap prior
    exact born late prior
  exact struckHome g s p cap ok scar shield code

/-- Two of the three launches survive on the same dated bands. -/
theorem records (s : Six.Schedule e) :
    ∃ skip : Fin 3, ∀ r, r ≠ skip → ∃ p : Record e r, fitsSix e s r p := by
  let q := e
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

/-- **The repeated read, reading side.** Two launches of three take the old letter as home. -/
theorem repeat_home (init : j.startBirth) {p : j.Pending} {u v : Time} {q : j.RecoveryWindow}
    (h : Cradle.Glass.Thrust.Reread p u z w v q) :
    ∃ s : Six.Schedule q, Born q s → ∃ skip : Fin 3, ∀ r, r ≠ skip →
      ∃ f : Record q r, fitsSix q s r f ∧ 
        f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h p.y u) := by
  have old := h.pair.repeated.old
  have cap : captures j.r j.h q.y q.u := by rw [h.place,h.first];exact old.1.1
  have uz : q.u ≤ z := by rw [h.first];exact h.pair.repeated.past.le
  have zv : z ≤ q.v := by rw [h.last];exact h.pair.repeated.step.le
  obtain ⟨s,top⟩ := plan init cap uz zv (by rw [h.place];exact h.pair.high)
    (by rw [h.place];exact h.pair.repeated.late)
  refine ⟨s,fun born => ?_⟩
  obtain ⟨skip,good⟩ := records s
  refine ⟨skip,fun r ne => ?_⟩
  obtain ⟨f,ok⟩ := good r ne
  refine ⟨f,ok,(home init cap s top (by rw [h.first];exact old.1.2.2.1)
    born f ok).trans ?_⟩
  rw [h.place,h.first]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.repeat_home
