module

public import Gacs.Paper.Frontier.HueKept
public import Wait.WindowBorn
public import Vote.Pass

/-! CLAUDE_1, 23 December 2026. §§19.6–11. Two passes with no strike between the start of the first and the
end of the second read the same input: home word, both side words and both voted tags. If the first pass of
all is undamaged, every later undamaged pass reads the same three words, whatever happened in between. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {z : Record e 0} {p : Record e r} {q : Record e k}

/-- The same flight, read as a record of the vote. -/
def Record.vote (p : Record e r) : Shelter.Any.Record e r := ⟨p.toFlight⟩

theorem vote_home (p : Record e r) : p.vote.home = p.home := rfl
theorem vote_left (p : Record e r) : p.vote.seen false = p.before 0 := rfl
theorem vote_right (p : Record e r) : p.vote.seen true = p.before 2 := rfl
theorem home_mid (p : Record e r) : p.home = p.before 1 := rfl

/-- **An undamaged first pass fixes the three words for every later undamaged pass.** -/
theorem same_words (first : fitsSix e s 0 z) (next : fitsSix e s r p) (y : Fin 3) :
    p.before y = z.before y :=
  (transport first next y).trans (transport first first y).symm

/-- One passage of members over both passes. -/
theorem calm_passage (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k)
    (dry : ¬risk e (s.ca r) (s.cb k)) : Passage j e.y p.a q.b s.pivot r := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have step := (s.compute r).right.ordered (s.compute k).left (by
    have := gap j.s s.above.core.size room lt
    omega)
  have ord := (s.compute r).order.trans (step.trans (s.compute k).order)
  obtain ⟨strip,_,_⟩ := Gate.sound s.above room (s.compute r).left (s.compute k).right ord dry
  rw [hp.2.1,hq.2.2.1]
  refine ⟨strip,room,?_,?_⟩
  · refine le_trans ?_ ((step.trans (s.compute k).order).le)
    have := p.run.passage.time
    rwa [hp.2.1,hp.2.2.1] at this
  intro i on
  have := p.run.passage.small on
  rwa [hp.2.1] at this

theorem calm_after (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k) : p.b ≤ q.a := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  rw [hp.2.2.1,hq.2.1]
  exact ((s.compute r).right.ordered (s.compute k).left (by
    have := gap j.s s.above.core.size room lt
    omega)).le

theorem calm_snap (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k)
    (dry : ¬risk e (s.ca r) (s.cb k)) (site : i < j.s.Q) (y : Fin 3) (lane : Bool) :
    Serving.snap j e.y q.dates (jobBegin j.s k y) i (Slot.box (sourceRail y) lane) =
    Serving.snap j e.y p.dates (jobBegin j.s r y) i (Slot.box (sourceRail y) lane) := by
  have b := calm_passage hp hq lt dry
  have after := calm_after hp hq lt
  obtain ⟨da,wa,la,ha⟩ := reading p y site
  obtain ⟨db,wb,lb,hb⟩ := reading q y site
  have hold := da.2.trans (after.trans db.1)
  have inside : Pulse.own (Slot.box (sourceRail y) lane) :=
    Or.inl (Legal.railLow (sourceFit y) lane)
  simp only [Serving.snap,ite_eq_left inside]
  have run := b.run site
  refine retained y lane hold site (run.during da.1 hold db.2) ?_
  intro t atT
  have whole := b.strip.rows t ⟨da.1.trans atT.1,atT.2.trans db.2⟩
  have low := b.strip.monotone site wa.le atT.1 (atT.2.trans db.2)
  have top := b.strip.monotone site (wa.le.trans atT.1) atT.2 db.2
  refine ⟨la.trans low,lt_of_le_of_lt (Nat.add_le_add_right top _) hb,?_⟩
  let row := (stateRow j.r j.h e.y t i).toHead
  have legal : Twelve.legal row := (j.cell (j.h (point j e.y i) t)).2.core.property
  have l := (inner_iff 0 row).mp ((Twelve.placed 0 row legal).1 ((whole.2.2 i site).2))
  exact (Int.emod_eq_of_lt l.1 l.2).symm.trans (whole.1.2 i site)

theorem calm_words (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k)
    (dry : ¬risk e (s.ca r) (s.cb k)) (y : Fin 3) : q.before y = p.before y := by
  let A := Ribbon.receiver305 g
  have words : Ribbon.wordAt (Height.checks j.s) (degree j.s A.degree) (sourceRail y)
        (Serving.snap j e.y q.dates (jobBegin j.s k y)) =
      Ribbon.wordAt (Height.checks j.s) (degree j.s A.degree) (sourceRail y)
        (Serving.snap j e.y p.dates (jobBegin j.s r y)) := by
    funext c d
    have span : RS.width (degree j.s A.degree) = 54*j.s.P := Height.width j.s A.scale
    have fits : d.val < 54*j.s.P := d.isLt.trans_eq span
    have top : c.val < Height.checks j.s + 8 := c.isLt
    have small : 54*j.s.P*c.val + d.val < j.s.Q := by
      have bound := Nat.mul_le_mul_right (54*j.s.P) top
      rw [Nat.succ_mul,Nat.mul_comm c.val] at bound
      exact (Nat.add_lt_add_left fits _).trans_le (bound.trans (Height.header j.s A.scale))
    dsimp only [Ribbon.wordAt]
    rw [show RS.width (degree j.s A.degree) * c.val = 54*j.s.P*c.val from congrArg (· * c.val) span]
    split
    · exact calm_snap hp hq lt dry small y false
    exact calm_snap hp hq lt dry small y true
  unfold Record.before Ribbon.readBand Ribbon.corrected Ribbon.direct
  exact congrArg (fun w => Ribbon.interpret j.s (Ribbon.Solo j.s) (fun i =>
    let c := Ribbon.cell (s:=j.s) (r:=A.degree) (Fin.castLE (A.headerWidth j.n) i)
    RS.Wire.decode (n:=Height.checks j.s) (t:=4) w c.1 c.2) (WidthZero.empty _)) words

theorem calm_tag (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k)
    (dry : ¬risk e (s.ca r) (s.cb k)) (site : i < j.s.Q) (d : Bool) :
    q.vote.tagAt d i = p.vote.tagAt d i := by
  have b := calm_passage hp hq lt dry
  have after := calm_after hp hq lt
  have la := p.run.launch i site
  have lb := q.run.launch i site
  have start : p.a ≤ p.run.boot i := (le_self_add.trans la.warm.le)
  have later : q.a ≤ q.run.boot i := (le_self_add.trans lb.warm.le)
  have size := (stages j.s).1
  have mark : Legal.OnRow (Adj.rowRail d) := by
    have := Bool.toNat_le d
    unfold Legal.OnRow Adj.rowRail Slot.flag;omega
  have first := (interval j.s r b.room).2.2.1
  have cap := (interval j.s k b.room).2.2.1
  have ready : enter j.s ≤ resetAge j.s r := by
    unfold enter resetAge Wave.origin
    omega
  exact Adj.rowFromJob (Ribbon.receiver305 g) j b site mark (b.small site)
    ready start (la.ends.trans (after.trans later)) lb.ends
    ((Nat.le_succ _).trans la.post.ge) (by
      change heightAt j e.y i (q.run.boot i) + 1 < j.s.process
      rw [lb.post];omega)

/-- The pivot member carries the color of the row to each pass. -/
theorem vote_hue (hp : fitsSix e s r p) :
    rowHue j e.y p.vote.a = (j.markAt (point j e.y s.pivot) e.u).color := by
  have top : p.a ≤ s.summit := by
    rw [hp.2.1]
    exact (s.compute r).order.le.trans (s.compute r).right.hi.le
  exact hue_from (ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt s.above.core.inner.2)
    (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).1 s.above.life ⟨p.within.1,top⟩

/-- An occupied home word is shown as the decoder shows it. -/
theorem vote_center (hp : fitsSix e s r p) (cap : captures j.r j.h e.y e.u)
    (home : p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u))
    (old : (fromRow j.r j.h e.y e.u).2.1.kind ≠ .vac) : p.vote.arg.center = fromRow j.r j.h e.y e.u := by
  have word := Nineteen.retained_at j.gridline cap.self
  have live : (Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u)).2.1.kind ≠ .vac := by
    exact fun gone => old ((congrArg (fun z : j.U.S => z.2.1.kind) word).trans
      ((content_kind (Ribbon.receiver305 g) j).trans gone))
  have hue : rowHue j e.y p.vote.a = rowHue j e.y e.u := (vote_hue hp).trans
    (hue_from (ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt s.above.core.inner.2) cap.1.2.2.1 s.above.life
      ⟨le_rfl,s.above.date.1⟩).symm
  change Upper.dye (rowHue j e.y p.vote.a) p.vote.home = _
  rw [hue,vote_home,home]
  exact (content_dye (Ribbon.receiver305 g) j live).symm.trans word.symm

/-- The same for a center seen occupied by the vote. -/
theorem vote_seat (hp : fitsSix e s r p) (cap : captures j.r j.h e.y e.u)
    (home : p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u))
    (old : p.vote.arg.center.2.1.kind ≠ .vac) : p.vote.arg.center = fromRow j.r j.h e.y e.u := by
  refine vote_center hp cap home fun gone => old ?_
  have word := Nineteen.retained_at j.gridline cap.self
  have same : p.vote.arg.center.2.1.kind = p.home.2.1.kind := rfl
  exact same.trans ((congrArg (fun z : j.U.S => z.2.1.kind) home).trans ((content_kind (Ribbon.receiver305 g) j).symm.trans
    ((congrArg (fun z : j.U.S => z.2.1.kind) word).symm.trans gone)))

/-- **No strike from one pass to the other: one input.** -/
theorem calm_arg (hp : fitsSix e s r p) (hq : fitsSix e s k q) (lt : r < k)
    (dry : ¬risk e (s.ca r) (s.cb k)) : q.vote.arg = p.vote.arg := by
  have size := (stages j.s).1
  have home : q.vote.home = p.vote.home := calm_words hp hq lt dry 1
  have side : q.vote.seen = p.vote.seen := by
    funext d
    cases d
    · exact calm_words hp hq lt dry 0
    exact calm_words hp hq lt dry 2
  have pin : q.vote.pin = p.vote.pin := by
    obtain ⟨l,m,x⟩ := Adj.locations (s:=j.s)
    funext d
    unfold Shelter.Any.Record.pin
    rw [calm_tag hp hq lt dry l,calm_tag hp hq lt dry m,calm_tag hp hq lt dry x]
  unfold Shelter.Any.Record.arg Shelter.Any.Record.bare
  rw [home,side,pin,vote_hue hp,vote_hue hq]

/-- With the first pass undamaged only the two voted tags can differ. -/
theorem first_arg (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (pin : p.vote.pin = z.vote.pin) : p.vote.arg = z.vote.arg := by
  have home : p.vote.home = z.vote.home := same_words first next 1
  have side : p.vote.seen = z.vote.seen := by
    funext d
    cases d
    · exact same_words first next 0
    exact same_words first next 2
  unfold Shelter.Any.Record.arg Shelter.Any.Record.bare
  rw [home,side,pin,vote_hue first,vote_hue next]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.calm_arg
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.first_arg
