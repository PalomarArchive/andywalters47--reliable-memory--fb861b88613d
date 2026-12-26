module

public import Estuary23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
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
open WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ} {e : j.New} {D : Bool}


theorem stepBack (p : j.RecoveryWindow) (s : Six.Schedule p)
    (au : p.u ≤ a) (ab : a ≤ b) (bd : b ≤ s.summit)
    (close : b ≤ a+300000000*j.s.high) :
    (stateRow j.r j.h p.y a s.pivot).age.val ≤
      (stateRow j.r j.h p.y b s.pivot).age.val + bridgeLimit j.s := by
  have mark := s.above
  have run := mark.life.during au ab bd
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite _ _ run.first
  have cost := j.grid_span run grid (n:=300000000) (by simpa using close)
  let age (i : ℕ) := (stateRow j.r j.h p.y (grid.date i) s.pivot).age
  have diff n (h : n ≤ grid.n) : (age 0).val ≤ (age n).val+n := by
    induction n with
    | zero => omega
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le h)
      have before := (grid.point (Nat.le_of_succ_le h))
      have later := grid.point h
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run grid h
      have r : (age i).val < j.s.U-1 :=
        (mark.measured _ ⟨au.trans before.1,before.2.1.trans bd⟩).2.1
      have l : (age (i+1)).val < j.s.U-1 :=
        (mark.measured _ ⟨au.trans later.1,later.2.1.trans bd⟩).2.1
      have pair := Stage.Chain.age_span m r l
      simp only [on_still (z := Gacs.Paper.Frontier.Shift.stored) rfl] at pair
      omega
  have k := diff grid.n le_rfl
  simp only [age,grid.first,grid.last] at k
  have Q := stockWidth j
  unfold bridgeLimit
  omega

/-- The same column belongs to both dry pieces, so the crossing
does not need an extra turn or a hypothesis on the upper display. -/
theorem summitBill (p : j.RecoveryWindow) (s : Six.Schedule p)
    (base : p.a = p.u)
    (guard : Harbor.nearGuard j p.y p.a)
    (reach : j.reach p.y x) (hit : j.h x z ∈ j.L.L.bad)
    (start : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit) :
    s.summit+10000000000000000000000000000000*halfRead j.s < p.u+j.s.next.high := by
  have f := Sprout.funds j
  have Q := stockWidth j
  have H := Span.wide j
  have room := Assembly.receiver.room g
  have big := passage_room j.s room
  have pos := Damage.positive j.s
  have core := s.above
  have page : j.protectedBand p.y p.a (min z p.u) s.summit := by
    apply guard.watch _ ((add_le_add_left core.date.2 _).trans p.stop)
    rw [base]
    rcases le_total z p.u with v|v
    · rw [min_eq_left v]
      rify at start H big pos ⊢;linarith only [start,H,big,pos]
    rw [min_eq_right v];rify at H big pos ⊢;linarith only [H,big,pos]
  have one : j.strike p.y (min z p.u) s.summit x z :=
    ⟨reach,(min_le_left _ _).trans_lt (lt_add_of_pos_right _ (by positivity)),
     le_self_add.trans (after.trans le_self_add),hit⟩
  have all (r : Time) (hit₀ : p.impact r) (late : r ≤ s.summit+3*j.s.high) :
      r < z+15*j.s.high ∧ z < r+15*j.s.high := by
    obtain ⟨low,y,inside,_,bad⟩ := hit₀
    have offered : j.reach p.y y := by
      rw [Ten.in_I] at inside
      simp only [Bool.false_eq_true,ite_false] at inside
      unfold Stage.reach;omega
    exact (j.near_hit page one ⟨offered,(min_le_right _ _).trans_lt (low.trans_le le_self_add),late,bad⟩).2
  let m := z+100000000*j.s.high
  let v := m+j.s.high
  have L : 400000000*j.s.high ≤ (bridgeLimit j.s:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 400000000 ≤ bridgeLimit j.s by unfold bridgeLimit;omega)) zero_le
  have begun : p.u ≤ v := by
    unfold v m;rify at start pos ⊢;linarith only [start,pos]
  have long : EarlyStrip.margin j v ≤ s.summit := by
    unfold EarlyStrip.margin v m;rify at H pos after ⊢;linarith only [H,pos,after]
  have ample : v+j.s.high ≤ s.summit := by
    unfold EarlyStrip.margin at long;rify at pos long ⊢;linarith only [pos,long]
  have tail : j.clearBand p.y m s.summit := by
    intro y hr q w e bad
    have left : p.u ≤ m := by unfold m;rify at start pos ⊢;linarith only [start,pos]
    have strike : j.strike p.y (min z p.u) s.summit y q :=
      ⟨hr,(min_le_right _ _).trans_lt (left.trans_lt w),e,bad⟩
    have bound := (j.near_hit page one strike).2.1
    unfold m at w;rify at w bound pos;linarith only [w,bound,pos]
  have strip : j.BodyStrip p.y v s.summit s.pivot := by
    refine j.body_warm_gate f tail le_rfl (le_self_add.trans ample) ⟨core.core.inner.1,core.core.inner.2,?_,?_⟩
    · intro y hy _
      by_contra lost
      obtain ⟨r,hr,rd,t⟩ := (core.measured _ ⟨begun.trans hy.1,hy.2⟩).2.2 lost
      have r₀ := (all r hr (rd.trans (add_le_add_left hy.2 _))).1
      have a₀ := hy.1
      unfold v m at a₀;rify at r₀ t a₀ pos;linarith only [r₀,t,a₀,pos]
    intro y hy
    exact (core.young _ ⟨begun.trans hy.1,hy.2⟩).below
  have on := Nat.lt_of_succ_lt core.core.inner.2
  have now := (strip.before_cut on ample le_rfl).1
  let q : Event := ⟨Nineteen.place j.s p.y s.pivot,s.summit⟩
  have span : Twenty.age j.r j.h q 0 ≤ j.s.U + bridgeLimit j.s := by
    unfold Twenty.age;rw [zero_mul,add_zero]
    exact (Fin.isLt _).le.trans le_self_add
  have prices := fits_join j.s room
  have close : s.summit ≤ q.t+(bridgeLimit j.s:Time)*j.s.high := le_self_add
  have finish (d : ℕ) (bound : 2*d ≤ j.s.plan.R*j.s.Q) (proof : Timed j.r j.h p.u q 0 d) :
      s.summit+10000000000000000000000000000000*halfRead j.s < p.u+j.s.next.high := by
    have price := j.passage_tail_bound room proof bound span (j.inside_radius now).le close
    exact (add_le_add_left le_self_add _).trans_lt price
  by_cases soon : z ≤ p.u+100000000*j.s.high
  · have dv : v ≤ p.u+(bridgeLimit j.s:Time)*j.s.high := by
      unfold v m;rify at soon pos L ⊢;linarith only [soon,pos,L]
    exact finish _ (by exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) prices)
      (strip.approach_end on dv ample)
  push Not at soon
  obtain ⟨b,eq⟩ := exists_add_of_le (show 20*j.s.high ≤ z by
    rify at soon pos ⊢;linarith only [pos,soon,NNReal.coe_nonneg p.u])
  rw [add_comm] at eq
  let a := p.u+j.s.high
  have available : a+j.s.high ≤ b := by
    unfold a;rify at soon eq pos ⊢;linarith only [soon,eq,pos]
  have ab := le_self_add.trans available
  have bv : b ≤ v := (le_self_add.trans eq.ge).trans (le_self_add.trans le_self_add)
  have bd := bv.trans (le_self_add.trans ample)
  have early : j.clearBand p.y p.u b := by
    intro y hr q w e bad
    have bound := (j.near_hit page one ⟨hr,(min_le_right _ _).trans_lt w,
      e.trans (add_le_add_left bd _),bad⟩).2.2
    rify at bound e pos eq;linarith only [bound,e,pos,eq]
  have left : j.BodyStrip p.y a b s.pivot := by
    refine j.body_warm_gate f early le_rfl ab ⟨core.core.inner.1,core.core.inner.2,?_,?_⟩
    · intro y hy _
      by_contra lost
      obtain ⟨r,hr,rd,t⟩ := (core.measured _ ⟨le_self_add.trans hy.1,hy.2.trans bd⟩).2.2 lost
      have r₀ := (all r hr (rd.trans (add_le_add_left (hy.2.trans bd) _))).2
      have yb := hy.2
      rify at r₀ rd yb eq pos;linarith only [r₀,rd,yb,eq,pos]
    intro y hy
    exact (core.young _ ⟨le_self_add.trans hy.1,hy.2.trans_le bd⟩).below
  have aTime : a ≤ p.u+(bridgeLimit j.s:Time)*j.s.high := by
    unfold a;rify at L pos ⊢;linarith only [L,pos]
  have first := left.approach_end on aTime available
  have old := (left.before_cut on available le_rfl).1
  have cost : v ≤ b+(bridgeLimit j.s:Time)*j.s.high := by
    unfold v m;rify at L pos eq ⊢;linarith only [L,pos,eq]
  have near : EarlyStrip.margin j v ≤ b+300000000*j.s.high := by
    unfold EarlyStrip.margin v m;rify at pos eq ⊢;linarith only [pos,eq]
  have cmp := stepBack p s (show p.u ≤ b from le_self_add.trans ab)
      (bv.trans le_self_add) long near
  have compare : Twenty.age j.r j.h ⟨Nineteen.place j.s p.y s.pivot,b⟩ 0 ≤
      (stateRow j.r j.h p.y (EarlyStrip.margin j v) s.pivot).age.val + 0*j.s.U + bridgeLimit j.s := by
    simp only [Twenty.age,zero_mul,add_zero]
    exact cmp
  exact finish _ prices (strip.resume_end on first bv cost (j.inside_radius old).le compare long)
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
