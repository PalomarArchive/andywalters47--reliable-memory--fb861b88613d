module

public import Lantern23.Ink

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.7, 20.2. The decision on every column that lived through the strike,
however near the strike it stands. Such a column has the same three panels as a protected one, so its result is that
of the letter that was computed; and a mark comes from that result only. If the colony is kept, no such column is
marked after its decision. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r k : Fin 3} {i : ℕ} {u v t T : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open WorkBand.Ballots

/-- The column lived from each intact pass to the date T, before its turnover, and after a pass its age never went
back into that pass. -/
structure Upto (s : Six.Schedule e) (i : ℕ) (T : Time) : Prop where
  on : i < j.s.Q
  life : ∀ {r} {q : Duet.Any.Record e r}, Duet.Any.fitsSix e s r q → MemberRun j.A (point j e.y i) q.a T
  below : ∀ {r} {q : Duet.Any.Record e r}, Duet.Any.fitsSix e s r q →
    ∀ w ∈ Set.Icc q.a T, heightAt j e.y i w < j.s.U-1
  cool : ∀ {r} {q : Duet.Any.Record e r}, Duet.Any.fitsSix e s r q →
    ∀ w ∈ Set.Icc q.b T, endAge j.s r ≤ heightAt j e.y i w

/-- The panel of a finished pass does not change. -/
theorem Upto.stored (c : Upto s i T) (hp : Duet.Any.fitsSix e s r p)
    (after : p.b ≤ t) (last : t ≤ T) (lane : Eval.Lane) :
    Ballots.bit j e.y i r lane t = Ballots.bit j e.y i r lane p.b := by
  have run := (c.life hp).during p.within.2.1.le after last
  let x := point j e.y i
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x after
  let A := Ribbon.receiver305 g
  let read := fun z => Ballots.held A.frame j.n z r lane
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x p.b) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have hold : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have cool := c.cool hp _ ⟨left,right.trans last⟩
      have live := run.active ⟨(l.point bound).1,(l.point bound).2.1⟩
      have past : ¬(Live.clock j.s (heightAt j e.y i (l.date n))).capture r.val = true :=
        fun h => cool.not_gt ((Ballots.active j.s r p.run.passage.room _).mp h).2
      have off : ¬(WorkBand.command A.frame j.n (j.h x w)).capture r.val = true := by
        rw [hold]
        exact past
      rw [← hold]
      exact quiet (n:=j.n) (WorkBand.sized A).rule act.called live off lane
  have done := each l.n le_rfl
  rw [l.last] at done
  exact done

theorem Upto.registered (c : Upto s i T) (hp : Duet.Any.fitsSix e s r p)
    (shown : Printed p) (start : p.a ≤ t) (last : t ≤ T)
    (high : heightAt j e.y i t+1 = j.s.process) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n
      (j.h (point j e.y i) t)).votes.localBits r = Eval.expected (j.U.Tr p.vote.arg).1 := by
  let a := Ribbon.receiver305 g
  refine Eq.trans ?_ (congrArg Eval.expected (WorkBand.Finish.issuedExact a j shown.1))
  funext l
  obtain ⟨width,inside⟩ := WorkBand.fitsLane a j (WorkBand.issued a j p.vote.arg) l
  have on := c.on
  have space := spanSize j.s r p.run.passage.room
  have right : Eval.target j.s l < j.s.Q := inside
  have hopsBound : Ballots.hops i (Eval.target j.s l) ≤ j.s.Q := by unfold Ballots.hops;omega
  have transmit (τ : Time) := broadcastFromPass (t:=τ) p.run (WorkBand.sized a) on right (shown.2 l)
  change Ballots.bit j e.y i r l t = _
  rcases le_total t p.b with within|later
  · exact transmit _ ⟨start,within⟩ (by omega)
  rw [c.stored hp later last l]
  have high₁ := c.cool hp p.b ⟨le_rfl,later.trans last⟩
  exact transmit _ ⟨p.within.2.1.le,le_rfl⟩ (by omega)

variable {arg : Ten.Input j.U.S}

/-- **The decision on a column that lived.** -/
theorem Upto.voted (c : Upto s i T) (h : Voices s arg p) (shown : Shown s)
    (phase : j.s.process ≤ heightAt j e.y i T) :
    (j.cell (j.h (point j e.y i) T)).2.result = Eval.marked (j.U.Tr arg).1 := by
  let y := point j e.y i
  have run := c.life h.fit
  have small : heightAt j e.y i p.a+1 < j.s.process := by
    have pay := p.run.passage.small c.on
    have right := (WorkBand.interval j.s r p.run.passage.room).2.2.1
    omega
  have upper : j.s.process < Stage.Ballot.ageAt j y T + 1 := Nat.lt_succ_of_le phase
  obtain ⟨u,v,after,before,call,last,_,result,_⟩ := Stage.Ballot.sourceAt run (c.below h.fit)
    j.s.process 1 (fun q => (j.cell q).2.result)
    (fun u => Live.decision (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h y u)).votes)
    (by
      intro grid k step diff
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) grid run step diff
      refine ⟨u,act,eq,fun _ => ?_⟩
      have live : (j.cell (j.h y (grid.date (k+1)))).2.kind = .member :=
        run.live _ ⟨(grid.point step).1,(grid.point step).2.1⟩
      exact Caller.recorded (Ribbon.receiver305 g) j (x:=j.h y u) ⟨_,rfl,act.called⟩
        (live.trans_ne (by decide)))
    small upper
  refine result.symm.trans ?_
  obtain ⟨m,matchers⟩ := h.choice
  apply Decision.marks _ _ m
  intro k ne
  obtain ⟨q,fit,agree,early⟩ := matchers k ne
  have got := c.registered fit (shown fit) (early.trans after.le) (call.before.le.trans before) last
  rw [agree] at got
  exact got

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove.Upto.voted
