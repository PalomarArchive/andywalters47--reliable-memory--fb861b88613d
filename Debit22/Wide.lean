module

public import Debit22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit.Wide
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}



theorem piece (run : MemberRun j.A x a b) (span : b ≤ a+100000000000000*j.s.high) :
    Phase.phase j x b ≤ Phase.phase j x a + 200000000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=100000000000000) (by simpa using span)
  let p (i : ℕ) := Phase.phase j x (grid.date i)
  have up (i : ℕ) (l : i ≤ grid.n) : p i ≤ p 0 + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p (i+1) ≤ p i + 1 := Phase.charge (j.pin_step run grid l)
      omega
  have fin := up grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega


structure Slice (j : MachineStage g) (o X : ℤ) (u v : Time) : Prop where
  birth : j.startBirth
  span : v ≤ u+100000000000000*j.s.high
  seen : ∀ x, (∃ k, x = pitch j o k) → |x-X| ≤ 1000000*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u v, viewed j.A x t

theorem onLine (m : belonging j.A o x t) : ∃ k, x = pitch j o k := by
  obtain ⟨i,_,rfl⟩ := Cradle.Splice.spot m
  exact ⟨i,rfl⟩

theorem Slice.price (read : Slice j o X u v) (atX : |x-X| ≤ 1000000*(j.s.B:ℤ))
    (start : u ≤ a) (order : a ≤ b) (stop : b ≤ v)
    (live : ∀ z ∈ Set.Icc a b, belonging j.A o x z) :
    Phase.phase j x b ≤ Phase.phase j x a + 200000000000002 := by
  have run : Seventeen.MemberRun j.A x a b := by
    refine ⟨j.ground,order,fun z t => (live z t).2,?_⟩
    intro z hz
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact (read.seen _ (onLine (live z hz)) atX z ⟨start.trans hz.1,hz.2.trans stop⟩ z le_rfl
      (lt_add_of_pos_right _ pos)).2
  exact piece run (stop.trans (read.span.trans (add_le_add_left start _)))

theorem Slice.path (read : Slice j o X u v) {y z : Event}
    (p : Seventeen.Locus.Path j.A u o y z n) (endAt : z.t ≤ v)
    (cost : |z.x-X| + (n:ℤ)*j.s.B ≤ 1000000*(j.s.B:ℤ)) :
    Phase.phase j z.x z.t ≤ Phase.phase j y.x y.t + n*200000000000002 := by
  induction p with
  | root => simp
  | @extend x r s t n dir h col step ih =>
    change |x-X| + (↑(n+1:ℕ):ℤ)*j.s.B ≤ _ at cost
    rw [Nat.cast_succ,add_mul,one_mul] at cost
    have stepD : |Gap15.near j.A x dir-x| = (j.s.B:ℤ) := by
      unfold Gap15.near
      rw [col.width]
      cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
    have nearD := abs_sub_le (Gap15.near j.A x dir) x X
    rw [stepD] at nearD
    have prev := ih ((le_self_add.trans step.read).trans (step.latest.trans endAt)) (by dsimp only; omega)
    have nn : 0 ≤ (n:ℤ)*j.s.B := by positivity
    have charge := read.price (x:=x) (by omega) (step.first.le.trans (le_self_add.trans step.read))
      step.latest endAt step.kept
    have eq : Phase.phase j (Gap15.near j.A x dir) r = Phase.phase j x s :=
      congrArg Phase.dist (step.grant.copy (j.table (Sprout.funds j)) col.width).2.2.2
    change Phase.phase j (Gap15.near j.A x dir) r ≤ _ at prev
    change Phase.phase j x t ≤ _
    omega

theorem conversion (read : Slice j o X u v) (atX : |x-X| ≤ 1000000*(j.s.B:ℤ))
    (start : u ≤ c) (stop : b ≤ v) (soon : c ≤ b)
    (old : belonging j.A o x b) (off : (atCell j.A ⟨x,c⟩).kind ≠ .member)
    (held : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind.live)
    (home : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind = .member → belonging j.A o x z) :
    Phase.phase j x b ≤ 200000000000002 := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot old
  let x := pitch j o i
  have tick (q : Time) : atCell j.A ⟨x,q⟩ = atCell j.A ⟨x,⌊q⌋₊⟩ :=
    congrArg (fun m => (j.cell m).2.core.val) (j.gridline x q)
  let P (k : ℕ) := (atCell j.A ⟨x,(k:Time)⟩).kind ≠ .member
  have bad : P ⌊c⌋₊ := by unfold P;rw [←tick c];exact off
  let k := Nat.findGreatest P ⌊b⌋₊
  have found : P k := Nat.findGreatest_spec (P:=P) (Nat.floor_mono soon) bad
  have early : ⌊c⌋₊ ≤ k := Nat.le_findGreatest (Nat.floor_mono soon) bad
  have prev : k < ⌊b⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    apply found
    rw [eq,← tick b]
    exact old.2
  have paid : (k:Time)+1 ≤ b := by
    simpa using (Nat.cast_le (α:=Time) |>.mpr (Nat.succ_le_of_lt prev)).trans (Nat.floor_le zero_le)
  have begun : c ≤ (k:Time)+1 := (Nat.lt_floor_add_one c).le.trans
    (add_le_add_left (Nat.cast_le.mpr early) _)
  have live : (atCell j.A ⟨x,(k:Time)⟩).kind.live := by
    rcases early.eq_or_lt with eq|lt
    · rw [←eq,← tick c]
      exact held c ⟨le_rfl,soon⟩
    exact held _ ⟨(Nat.lt_floor_add_one c).le.trans (by exact_mod_cast (Nat.succ_le_of_lt lt)),
      le_self_add.trans paid⟩
  have last (z : Time) (hz : z ∈ Set.Icc ((k:Time)+1) b) : belonging j.A o x z := by
    apply home z ⟨begun.trans hz.1,hz.2⟩
    by_contra notMem
    have f : P ⌊z⌋₊ := by unfold P;rw [←tick z];exact notMem
    have newer : k+1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz.1)
    exact (not_le_of_gt (Nat.lt_succ_self _)) (newer.trans (Nat.le_findGreatest (Nat.floor_mono hz.2) f))
  have reset := stockReset read.birth (read.seen x ⟨i,rfl⟩ atX _ ⟨start.trans begun,paid.trans stop⟩) live found
    (last _ ⟨le_rfl,paid⟩).2
  have fee := read.price atX (start.trans begun) paid stop last
  change posAge j x ((k:Time)+1) = 0 at reset
  have zero : Phase.phase j x ((k:Time)+1) = 0 := by
    change min (posAge j x ((k:Time)+1)) _ = 0
    rw [reset,zero_min]
  rwa [zero,zero_add] at fee

/-- If a member at one of the pitches of a real birth has already visited the
    middle of the clock, follow it through an arbitrary sequence of grants.
    No assumption of youth on the way, or of quiet outside the local band. -/
theorem middle {j : MachineStage g} (e : j.New) {u v : Time} (i : ℕ)
    (read : Slice j e.x (pitch j e.x i) u v)
    (cols : ∀ y, ((∃ k, y = pitch j e.x k) ∧ |y-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ)) → Seventeen.Locus.Column j.A y u v)
    (mem : belonging j.A e.x (pitch j e.x i) v) (ord : u ≤ v)
    (large : 10000000000000000000000 < Phase.phase j (pitch j e.x i) v) :
    ∃ y, |y-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ) ∧
      ∃ z ∈ Set.Icc u (u+4*j.s.high), belonging j.A e.x y z ∧
        Phase.phase j (pitch j e.x i) v ≤ Phase.phase j y z + 10000000000000000000000 := by
  have funds := Sprout.funds j
  have law := j.protocol funds
  have paid : v ≤ u+reachSpan j.s := by
    refine read.span.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j; omega : 100000000000000 ≤ 10000000*j.s.Q)
  have lag := paid.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders
    (P:={y | (∃ k, y = pitch j e.x k) ∧ |y-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ)}) cols mem ord le_rfl (within_J lag) slack
  have budget : k.paid < 10000 := by
    by_contra! unjust
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (10000:Time) ≤ k.paid := by exact_mod_cast unjust
    have under := (mul_le_mul_of_nonneg_right one zero_le).trans bad
    have fee := beforeRelease j.s
    have pos := Damage.positive j.s
    rify at under fee pos
    linarith only [under,fee,pos]
  have len : k.length ≤ 1000000 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rw [show healSpan = 43 by decide] at h
    omega
  have d : |k.old.x-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have bound := read.path k.trace le_rfl (by
    dsimp only;rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  change Phase.phase j (pitch j e.x i) v ≤ Phase.phase j k.old.x k.old.t + k.length*200000000000002 at bound
  refine ⟨k.old.x,d,?_⟩
  rcases le_total k.old.t (u+4*j.s.high) with early|later
  · exact ⟨k.old.t,⟨k.dates.1,early⟩,k.mem,by omega⟩
  have root := (cols k.old.x ⟨onLine k.mem,d⟩).short k.dates.2
  have wait : u+j.s.high < u+4*j.s.high := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have along := initial_segment root (j.table funds) (k.stop ⟨onLine k.mem,d⟩) k.mem wait later
  have base (z : Time) (r : z ∈ Set.Icc (u+4*j.s.high) k.old.t)
      (kind : (atCell j.A ⟨k.old.x,z⟩).kind = .member) : belonging j.A e.x k.old.x z := by
    have live : heldFrom j.A e.x z k.old :=
      ⟨r.2,k.mem,fun p hit => along.2.2 p ⟨r.1.trans hit.1,hit.2⟩⟩
    exact (live.current root (j.table funds) (wait.trans_le r.1) le_rfl
      (read.seen _ (onLine k.mem) d _ k.dates)
      (read.seen _ (onLine k.mem) d _ ⟨le_self_add.trans r.1,r.2.trans k.dates.2⟩) kind).1
  have all (z : Time) (hz : z ∈ Set.Icc (u+4*j.s.high) k.old.t) : belonging j.A e.x k.old.x z := by
    apply base z hz
    by_contra off
    have cost := conversion read d (le_self_add.trans hz.1) k.dates.2 hz.2 k.mem off
      (fun v date => along.2.2 v ⟨hz.1.trans date.1,date.2⟩)
      (fun v date => base v ⟨hz.1.trans date.1,date.2⟩)
    omega
  have cost := read.price d le_self_add later k.dates.2 all
  exact ⟨_,⟨le_self_add,le_rfl⟩,all _ ⟨le_rfl,later⟩,by omega⟩



end
end Gacs.Paper.Frontier.Cradle.Glass.Debit.Wide
