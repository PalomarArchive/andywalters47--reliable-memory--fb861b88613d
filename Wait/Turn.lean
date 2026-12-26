module

public import Wait.Warm

/-! CLAUDE_1, 22 December 2026. §17.5. A site away from its cut only climbs. So a row
that is warm at q and lower at a later date has turned over in between, and just before
the first cold date it stood, full and stamped, near the top of its period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s E : Time}
    {i k n m : ℕ}

theorem Strip.rise (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ u)
    (inside : Dusk.Bulk j.s i) (hot : heated j o u i) (uv : u ≤ v)
    (near : v ≤ u+Pace.block j) (done : v ≤ E) :
    belonging j.A o (pitch j o i) v ∧ posAge j (pitch j o i) u ≤ posAge j (pitch j o i) v ∧
      posAge j (pitch j o i) v ≤ posAge j (pitch j o i) u+1000000 :=
  (Span.localRate f.dry f.warm f.spent f.row (bulk inside) early (uv.trans done) hot.1 hot.2
    u v uv done le_self_add near near).2

theorem Strip.climb (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ u)
    (inside : Dusk.Bulk j.s i) (n : ℕ) : ∀ {v}, u ≤ v → v ≤ E →
    (∀ t ∈ Set.Ico u v, heated j o t i) → heated j o u i → v ≤ u+(n:Time)*Pace.block j →
    belonging j.A o (pitch j o i) v ∧ posAge j (pitch j o i) u ≤ posAge j (pitch j o i) v ∧
      posAge j (pitch j o i) v ≤ posAge j (pitch j o i) u+n*1000000 := by
  induction n with
  | zero =>
    intro v uv _ _ hot near
    rw [Nat.cast_zero,zero_mul,add_zero] at near
    obtain rfl := le_antisymm uv near
    exact ⟨hot.1,le_rfl,by omega⟩
  | succ n ih =>
    intro v uv done all hot near
    rcases le_total v (u+Pace.block j) with short|long
    · have one := f.rise early inside hot uv short done
      exact ⟨one.1,one.2.1,one.2.2.trans (by omega)⟩
    obtain ⟨c,eq⟩ := exists_add_of_le (le_add_self.trans long)
    rw [add_comm] at eq
    have unit : (0:Time) < Pace.block j := zero_lt_one.trans_le (Pace.unitBlock j)
    have uc : u ≤ c := by rw [eq] at long; exact le_of_add_le_add_right long
    have cv : c < v := by rw [eq]; exact lt_add_of_pos_right _ unit
    have nc : c ≤ u+(n:Time)*Pace.block j := by
      rw [eq,Nat.cast_succ,add_mul,one_mul,←add_assoc] at near
      exact le_of_add_le_add_right near
    have first := ih uc (cv.le.trans done) (fun t h => all t ⟨h.1,h.2.trans cv⟩) hot nc
    have last := f.rise (early.trans uc) inside (all c ⟨uc,cv⟩) cv.le eq.le done
    refine ⟨last.1,first.2.1.trans last.2.1,last.2.2.trans ?_⟩
    have := first.2.2
    omega

/-- The first cold date after a warm one. -/
theorem Strip.turn (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ q)
    (warm : fullHeat j o q) (qa : q ≤ a) (done : a ≤ E) (inside : Dusk.Bulk j.s i)
    (drop : posAge j (pitch j o i) a < posAge j (pitch j o i) q) :
    ∃ m : ℕ, q < m ∧ (m:Time) ≤ a ∧ ¬fullHeat j o m ∧ ∀ t ∈ Set.Ico q (m:Time), fullHeat j o t := by
  let P (n : ℕ) := q < (n:Time) ∧ ¬fullHeat j o n
  have found (t : Time) (qt : q ≤ t) (cold : ¬fullHeat j o t) : P ⌊t⌋₊ := by
    have off : ¬fullHeat j o ⌊t⌋₊ := fun h => cold ((grid j o t).mpr h)
    refine ⟨?_,off⟩
    by_contra! le
    have eq : ⌊t⌋₊ = ⌊q⌋₊ := le_antisymm (Nat.le_floor le) (Nat.floor_mono qt)
    rw [eq] at off
    exact off ((grid j o q).mp warm)
  by_cases all : ∀ t ∈ Set.Ico q a, fullHeat j o t
  · obtain ⟨n,big⟩ := exists_nat_ge ((a:Time)/Pace.block j)
    have unit : (0:Time) < Pace.block j := zero_lt_one.trans_le (Pace.unitBlock j)
    have near : a ≤ q+(n:Time)*Pace.block j := ((div_le_iff₀ unit).mp big).trans le_add_self
    have up := f.climb early inside n qa done (fun t h => all t h i inside) (warm i inside) near
    exact (drop.not_ge up.2.1).elim
  push Not at all
  obtain ⟨t,date,cold⟩ := all
  have some : ∃ n, P n := ⟨_,found t date.1 cold⟩
  have good := Nat.find_spec some
  have below : ((Nat.find some:ℕ):Time) ≤ t :=
    (Nat.cast_le.mpr (Nat.find_min' some (found t date.1 cold))).trans (Nat.floor_le zero_le)
  refine ⟨Nat.find some,good.1,below.trans date.2.le,good.2,?_⟩
  intro r h
  by_contra no
  exact h.2.not_ge ((Nat.cast_le.mpr (Nat.find_min' some (found r h.1 no))).trans
    (Nat.floor_le zero_le))

/-- A full row whose inner sites are all warm lies in a single period. -/
theorem one_period (row : cohort j.r j.h o v) (warm : fullHeat j o v) : members j.r j.h o v := by
  have width := Debit.broadWidth j
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro p on
  change p+1 < j.s.Q at on
  rcases (row.1.1.2 p on).2.2.1 with agree|cut
  · exact agree.1
  exfalso
  have cross : straddle (s:=j.s) (stateRow j.r j.h o v p) (stateRow j.r j.h o v (p+1)) := cut.crossing
  have atP : Stage.edgeAge (s:=j.s) 2 (stateRow j.r j.h o v p).age := by
    unfold straddle cutPair at cross
    unfold Stage.edgeAge
    omega
  obtain ⟨k,near,l,r⟩ := Dusk.near j (i:=p) (by omega)
  have good := (warm k near).2
  have paid := Debit.onRow (s:=j.s) (n:=2200) row.1 (i:=p) (by omega)
    (k:=k) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1000) near.2.1) atP l r
  change j.s.Q ≤ 8*min (stateRow j.r j.h o v k).age.val (j.s.U-(stateRow j.r j.h o v k).age.val) at good
  unfold Stage.edgeAge at paid
  omega

/-- The last warm row before a turn is stamped and high. -/
theorem Strip.crest (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ q)
    (room : q+100000000000000000*j.s.high+1 ≤ (m:Time)) (done : (m:Time) ≤ E)
    (cold : ¬fullHeat j o m) (all : ∀ t ∈ Set.Ico q (m:Time), fullHeat j o t) :
    ∃ z, q ≤ z ∧ z < m ∧ candidate j.r j.h o z ∧ Nineteen.anchor j.r j.h o z := by
  have pos := Damage.positive j.s
  obtain ⟨c,eq⟩ := exists_add_of_le (le_add_self.trans room)
  rw [add_comm] at eq
  have low : q+100000000000000000*j.s.high ≤ c := by
    rw [eq] at room; exact le_of_add_le_add_right room
  have cm : c < m := by rw [eq]; exact lt_add_of_pos_right _ one_pos
  obtain ⟨u,span⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at span
  have qu : q ≤ u := by rw [span] at low; exact le_of_add_le_add_right low
  have glow : Glow j o d w E u c := ⟨f,early.trans qu,
    fun t h => all t ⟨qu.trans h.1,h.2.trans_lt cm⟩,span.ge,cm.le.trans done⟩
  obtain ⟨r,ur,rc,_,row⟩ := glow.held
  have after : u ≤ r+900000000001*j.s.high := ur.trans le_self_add
  have full := one_period (row _ ⟨le_self_add,le_rfl⟩)
    (all _ ⟨qu.trans after,rc.trans_lt cm⟩)
  have ready := f.reserve (early.trans (qu.trans after)) (rc.trans (cm.le.trans done))
  obtain ⟨z,zt,recent,entry,body,same⟩ := Stage.WindowCost.LiveWindow.stamp (j:=j) ready full
  have uz : u ≤ z := by
    rify at ur recent pos ⊢
    linarith only [ur,recent,pos]
  refine ⟨z,qu.trans uz,zt.trans_lt (rc.trans_lt cm),entry,.inr ⟨body,?_⟩⟩
  unfold fullHeat at cold
  push Not at cold
  obtain ⟨i,inside,lost⟩ := cold
  have site := (bulk inside).site
  have hot := all c ⟨le_self_add.trans low,cm⟩ i inside
  have last := f.rise (early.trans (le_self_add.trans low)) inside hot cm.le
    (by rw [eq]; exact add_le_add_right (Pace.unitBlock j) _) done
  have near : c ≤ r+900000000001*j.s.high+((1000000000:ℕ):Time)*Pace.block j := by
    unfold Pace.block
    push_cast
    rify at span after pos ⊢
    linarith only [span,after,pos]
  have up := f.climb (early.trans (qu.trans after)) inside 1000000000 rc (cm.le.trans done)
    (fun t h => all t ⟨qu.trans (after.trans h.1),h.2.trans cm⟩ i inside)
    (all _ ⟨qu.trans after,rc.trans_lt cm⟩ i inside) near
  have top : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) m := fun h => lost ⟨last.1,h⟩
  have high := hot.2
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j o i) m) (j.s.U-posAge j (pitch j o i) m) at top
  change j.s.Q ≤ 8*min (posAge j (pitch j o i) c) (j.s.U-posAge j (pitch j o i) c) at high
  have mid : j.s.Q/2 < j.s.Q := by omega
  have flat := pitch_distance (n:=j.s.Q/2+1) full.2.1 mid _ site (by omega) (by omega)
  have wide := Debit.broadWidth j
  have state := congrArg (fun y => y.age.val) (same z ⟨le_rfl,zt⟩)
  change (stateRow j.r j.h o z (j.s.Q/2)).age.val = _ at state
  change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val+3*j.s.Q
  rw [state]
  change posAge j (pitch j o i) (r+900000000001*j.s.high) ≤ _ at flat
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.turn
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.crest
