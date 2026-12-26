module

public import Ports.Lanes

/-! CLAUDE_1, 24 December 2026. §§8.4, 18, 20.2. **When the lanes of a colony can change at all.** Up to its closing work a member
rewrites its utility lanes only in the last call ages of the two passes that recheck them. Outside those ages every cell of
the row, damaged long ago or not, shows the same bits at all dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o : ℤ} {i : ℕ} {a b t v u w q : Time}

/-- The ages in which one recheck rewrites the utility lanes. -/
def Turning (s : Level) (n : ℕ) : Prop := ∃ h : Fin 6, bank h = Slot.util ∧ Legal.ballot s h ≤ n ∧ n < leave s h

/-- One call of a member in the ages of the rechecks. -/
theorem call_keeps (on : i < j.s.Q) (live : (j.cell (j.h (point j o i) q)).2.kind = .member)
    (kept : (j.cell (j.h (point j o i) t)).2.kind = .member)
    (site : (j.cell (j.h (point j o i) q)).2.core.val.addr.val = i)
    (act : PhysicalRead j.A (point j o i) w t) (held : j.h (point j o i) w = j.h (point j o i) q)
    (hot : enter j.s ≤ heightAt j o i q) (mid : heightAt j o i q < leave j.s 5) (cool : heightAt j o i q+1 < j.s.process)
    (off : ¬Turning j.s (heightAt j o i q)) (lane : Bool) :
    Serving.plane j o t i (Slot.box Slot.util lane) = Serving.plane j o q i (Slot.box Slot.util lane) := by
  let A := Ribbon.receiver305 g
  let x := point j o i
  have room := big_room g j
  have small := railLow (by decide : Slot.util < 30) lane
  let L := (localVisit j.s 0).legalPeriod
  have five : leave j.s 5 = enter j.s+6*L := by
    simp only [leave,cycleAt,show (5 : Fin 6).val = 5 from rfl]
    omega
  have posL : 0 < L := by
    by_contra! h
    rw [Nat.le_zero.mp h] at five
    omega
  let n := (heightAt j o i q-enter j.s)/L
  have n6 : n < 6 := by rw [Nat.div_lt_iff_lt_mul posL]; omega
  let h : Fin 6 := ⟨n,n6⟩
  have lo : cycleAt j.s h ≤ heightAt j o i q := by
    have := Nat.div_mul_le_self (heightAt j o i q-enter j.s) L
    change enter j.s+n*L ≤ _
    change n*L ≤ _ at this
    omega
  have hi : heightAt j o i q < leave j.s h := by
    have a := Nat.lt_div_mul_add (a:=heightAt j o i q-enter j.s) posL
    change _ < enter j.s+n*L+L
    change _ < n*L+L at a
    omega
  have work : sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j o i q))) (Slot.box Slot.util lane) .keep := by
    refine spared_op h on lane lo hi (by decide) (by decide) (fun eq => ?_) ?_
    · by_contra! due
      exact off ⟨h,eq.symm,due,hi⟩
    intro w eq
    unfold Slot.util Slot.check at eq
    omega
  have off' : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
    rw [held]
    have := (stages j.s).2
    change heightAt j o i q ≠ j.s.U-1
    omega
  obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
    (show (j.cell (j.h x t)).2.kind.live by rw [kept];decide) off'
  let z := Caller.Field.sampleAt A j o i w
  have face : z.center.head = Live.face (j.cell (j.h x q)).2 (Caller.bank A.frame j.n (j.h x q)).fresh := by
    rw [← held];exact head
  have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x q) := by rw [← held];exact old
  have now : z.center.head.age = heightAt j o i q := by rw [face];rfl
  have pos : z.center.head.addr = i := by rw [face];exact site
  have step := Legal.assigned (k:=Slot.box Slot.util lane) (s:=j.s) z adv aux
    (by rw [face];exact decide_eq_true live) (by rw [now];exact (Nat.le_add_right _ _).trans hot)
    (by rw [now];exact cool) (Or.inl small) (cmd:=.keep) (by rw [now,pos];exact work)
  refine ((bits _ (small.trans_le (by decide))).trans step).trans ?_
  rw [sameMem]; rfl

theorem home_place (row : members j.r j.h o t) (on : i < j.s.Q) :
    (j.cell (j.h (point j o i) t)).2.kind = .member ∧ (j.cell (j.h (point j o i) t)).2.core.val.addr.val = i := by
  have kind : (j.cell (j.h (point j o i) t)).2.kind = .member := (row.2.2 _ on).2
  let y := (stateRow j.r j.h o t i).toHead
  have g : Twelve.legal y := (j.cell (j.h (point j o i) t)).2.core.property
  have l := (inner_iff 0 y).mp ((Twelve.placed 0 y g).1 kind)
  exact ⟨kind,(Int.emod_eq_of_lt l.1 l.2).symm.trans (row.1.2 i on)⟩

theorem leave_ready (s : Level) : leave s 5 = Warp.ready (localVisit s 0) := by
  simp only [leave,cycleAt,enter,Warp.ready,show (5 : Fin 6).val = 5 from rfl]
  change s.compute + Eval.unit s + 5*(localVisit s 0).legalPeriod +
    (localVisit s 0).legalPeriod = s.compute + (Eval.unit s + 6*(localVisit s 0).legalPeriod)
  omega

/-- **Outside the turning ages the lanes of a row stand still.** -/
theorem lanes_stay (on : i < j.s.Q) (ab : a ≤ b) (row : ∀ t ∈ Set.Icc a b, members j.r j.h o t)
    (tests : ∀ t ∈ Set.Icc a b, guard j.M j.h (point j o i) t true)
    (mono : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t → heightAt j o i s ≤ heightAt j o i t)
    (cool : ∀ t ∈ Set.Icc a b, heightAt j o i t+1 < j.s.process)
    (off : ∀ t ∈ Set.Icc a b, ¬Turning j.s (heightAt j o i t)) (lane : Bool) :
    Serving.plane j o b i (Slot.box Slot.util lane) = Serving.plane j o a i (Slot.box Slot.util lane) := by
  let x := point j o i
  have run : MemberRun j.A x a b := ⟨j.ground,ab,fun t ht => ((row t ht).2.2 _ on).2,tests⟩
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x ab
  have each (n : ℕ) (bound : n ≤ l.n) :
      Serving.plane j o (l.date n) i (Slot.box Slot.util lane) = Serving.plane j o a i (Slot.box Slot.util lane) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg (Caller.Field.pin (Ribbon.receiver305 g) j (Slot.box Slot.util lane)) same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have held : j.h x w = j.h x (l.date n) := eq
      have d : l.date n ∈ Set.Icc a b := ⟨(l.point prev).1,(l.point prev).2.1⟩
      have d' : l.date (n+1) ∈ Set.Icc a b := ⟨(l.point bound).1,(l.point bound).2.1⟩
      have step := l.strict _ _ (Nat.lt_succ_self _) bound
      obtain ⟨live,site⟩ := home_place (row _ d) on
      have kept := (home_place (row _ d') on).1
      -- between the two dates the cell does not change
      let r := max w (l.date n)
      have wr : w ≤ r := le_max_left _ _
      have rt : r < l.date (n+1) := max_lt act.before step
      have still (s : Time) (hs : w ≤ s) (st : s < l.date (n+1)) : j.h x s = j.h x (l.date n) :=
        (act.held s hs st).trans held
      have at_r := still r wr rt
      have dr : r ∈ Set.Icc a b := ⟨d.1.trans (le_max_right _ _),rt.le.trans d'.2⟩
      have base : Serving.plane j o r i (Slot.box Slot.util lane) = Serving.plane j o (l.date n) i (Slot.box Slot.util lane) :=
        congrArg (Caller.Field.pin (Ribbon.receiver305 g) j (Slot.box Slot.util lane)) at_r
      have run' : MemberRun j.A x r (l.date (n+1)) := run.during dr.1 rt.le d'.2
      have age (s : Time) (hs : s ∈ Set.Ico r (l.date (n+1))) : heightAt j o i s = heightAt j o i (l.date n) :=
        congrArg (fun c => (j.cell c).2.core.val.age.val) (still s (wr.trans hs.1) hs.2)
      have place (s : Time) (hs : s ∈ Set.Ico r (l.date (n+1))) :=
        (home_place (row s ⟨dr.1.trans hs.1,hs.2.le.trans d'.2⟩) on).2
      rcases lt_or_ge (heightAt j o i (l.date n)) (enter j.s) with cold|hot
      · exact (arrivalBit lane rt.le on run' fun s hs => ⟨(age s hs).trans_lt cold,place s hs⟩).trans base
      rcases lt_or_ge (heightAt j o i (l.date n)) (leave j.s 5) with mid|done
      · exact call_keeps on live kept site act held hot mid (cool _ d) (off _ d) lane
      refine Eq.trans (retained 1 lane rt.le on run' fun s hs => ?_) base
      have ds : s ∈ Set.Icc a b := ⟨dr.1.trans hs.1,hs.2.trans d'.2⟩
      exact ⟨leave_ready j.s ▸ done.trans (mono _ d _ ds ((le_max_right _ _).trans hs.1)),cool _ ds,(home_place (row _ ds) on).2⟩
  have good := each _ le_rfl
  rw [l.last] at good
  exact good

/-- The ages of one recheck lie far from the end of a period. -/
theorem ballot_low (j : Stage (Assembly.receiver.design g) g.val) (h : Fin 6) {A B : ℕ} (size : j.s.process+A+B = j.s.U) :
    Legal.ballot j.s h+j.s.Q ≤ j.s.process ∧ 8*(Legal.ballot j.s h) ≤ 7*j.s.U := by
  have room := big_room g j
  obtain ⟨_,b,c,d⟩ := Legal.dates j.s h room
  have two := (interval j.s 2 room).2.2.1
  have e := spanEnd j.s h
  change cycleAt j.s h+(localVisit j.s 0).legalPeriod = _ at e
  have p : j.s.process = j.s.compute+j.s.compute := rfl
  have four : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit; omega
  have r0 : resetAge j.s 0 = j.s.compute+2*Eval.unit j.s := by simp [resetAge,Wave.origin]
  have r2 : resetAge j.s 2 = j.s.compute+2*Eval.span j.s+2*Eval.unit j.s := by simp [resetAge,Wave.origin]
  rw [r0] at c d
  rw [r2] at two
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.lanes_stay
