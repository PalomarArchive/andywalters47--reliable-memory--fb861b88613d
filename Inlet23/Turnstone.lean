module

public import Shoal23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit.Peel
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



theorem piece (run : MemberRun j.A x a b) (span : b ≤ a+30000000000*j.s.high) :
    Phase.phase j x b ≤ Phase.phase j x a + 60000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=30000000000) (by simpa using span)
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
  span : v ≤ u+30000000000*j.s.high
  seen : ∀ x, (∃ k, x = pitch j o k) → |x-X| ≤ 150*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u v, viewed j.A x t

theorem onLine (m : belonging j.A o x t) : ∃ k, x = pitch j o k := by
  obtain ⟨i,_,rfl⟩ := Cradle.Splice.spot m
  exact ⟨i,rfl⟩

theorem Slice.price (read : Slice j o X u v) (atX : |x-X| ≤ 150*(j.s.B:ℤ))
    (start : u ≤ a) (order : a ≤ b) (stop : b ≤ v)
    (live : ∀ z ∈ Set.Icc a b, belonging j.A o x z) :
    Phase.phase j x b ≤ Phase.phase j x a + 60000000002 := by
  have run : Seventeen.MemberRun j.A x a b := by
    refine ⟨j.ground,order,fun z t => (live z t).2,?_⟩
    intro z hz
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact (read.seen _ (onLine (live z hz)) atX z ⟨start.trans hz.1,hz.2.trans stop⟩ z le_rfl
      (lt_add_of_pos_right _ pos)).2
  exact piece run (stop.trans (read.span.trans (add_le_add_left start _)))

theorem Slice.path (read : Slice j o X u v) {y z : Event}
    (p : Seventeen.Locus.Path j.A u o y z n) (endAt : z.t ≤ v)
    (cost : |z.x-X| + (n:ℤ)*j.s.B ≤ 150*(j.s.B:ℤ)) :
    Phase.phase j z.x z.t ≤ Phase.phase j y.x y.t + n*60000000002 := by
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

theorem conversion (read : Slice j o X u v) (atX : |x-X| ≤ 150*(j.s.B:ℤ))
    (start : u ≤ c) (stop : b ≤ v) (soon : c ≤ b)
    (old : belonging j.A o x b) (off : (atCell j.A ⟨x,c⟩).kind ≠ .member)
    (held : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind.live)
    (home : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind = .member → belonging j.A o x z) :
    Phase.phase j x b ≤ 60000000002 := by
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
theorem middle {j : MachineStage g} {o : ℤ} {u v : Time} (i : ℕ)
    (read : Slice j o (pitch j o i) u v)
    (cols : ∀ y, ((∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 150*(j.s.B:ℤ)) → Seventeen.Locus.Column j.A y u v)
    (mem : belonging j.A o (pitch j o i) v) (ord : u ≤ v)
    (large : 10000000000000000000000 < Phase.phase j (pitch j o i) v) :
    ∃ y, |y-pitch j o i| ≤ 150*(j.s.B:ℤ) ∧
      ∃ z ∈ Set.Icc u (u+4*j.s.high), belonging j.A o y z ∧
        Phase.phase j (pitch j o i) v ≤ Phase.phase j y z + 10000000000000000000000 := by
  have funds := Sprout.funds j
  have law := j.protocol funds
  have paid : v ≤ u+reachSpan j.s := by
    refine read.span.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j; omega : 30000000000 ≤ 10000000*j.s.Q)
  have lag := paid.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders
    (P:={y | (∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 150*(j.s.B:ℤ)}) cols mem ord le_rfl (within_J lag) slack
  have budget : k.paid < 3 := by
    by_contra! unjust
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (3:Time) ≤ k.paid := by exact_mod_cast unjust
    have under := (mul_le_mul_of_nonneg_right one zero_le).trans bad
    have fee := beforeRelease j.s
    have pos := Damage.positive j.s
    rify at under fee pos
    linarith only [under,fee,pos]
  have len : k.length ≤ 150 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rw [show healSpan = 43 by decide] at h
    omega
  have d : |k.old.x-pitch j o i| ≤ 150*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have bound := read.path k.trace le_rfl (by
    dsimp only;rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  change Phase.phase j (pitch j o i) v ≤ Phase.phase j k.old.x k.old.t + k.length*60000000002 at bound
  refine ⟨k.old.x,d,?_⟩
  rcases le_total k.old.t (u+4*j.s.high) with early|later
  · exact ⟨k.old.t,⟨k.dates.1,early⟩,k.mem,by omega⟩
  have root := (cols k.old.x ⟨onLine k.mem,d⟩).short k.dates.2
  have wait : u+j.s.high < u+4*j.s.high := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have along := initial_segment root (j.table funds) (k.stop ⟨onLine k.mem,d⟩) k.mem wait later
  have base (z : Time) (r : z ∈ Set.Icc (u+4*j.s.high) k.old.t)
      (kind : (atCell j.A ⟨k.old.x,z⟩).kind = .member) : belonging j.A o k.old.x z := by
    have live : heldFrom j.A o z k.old :=
      ⟨r.2,k.mem,fun p hit => along.2.2 p ⟨r.1.trans hit.1,hit.2⟩⟩
    exact (live.current root (j.table funds) (wait.trans_le r.1) le_rfl
      (read.seen _ (onLine k.mem) d _ k.dates)
      (read.seen _ (onLine k.mem) d _ ⟨le_self_add.trans r.1,r.2.trans k.dates.2⟩) kind).1
  have all (z : Time) (hz : z ∈ Set.Icc (u+4*j.s.high) k.old.t) : belonging j.A o k.old.x z := by
    apply base z hz
    by_contra off
    have cost := conversion read d (le_self_add.trans hz.1) k.dates.2 hz.2 k.mem off
      (fun v date => along.2.2 v ⟨hz.1.trans date.1,date.2⟩)
      (fun v date => base v ⟨hz.1.trans date.1,date.2⟩)
    omega
  have cost := read.price d le_self_add later k.dates.2 all
  exact ⟨_,⟨le_self_add,le_rfl⟩,all _ ⟨le_rfl,later⟩,by omega⟩



theorem collarColumn (mid : Stage.inside j.s i 1)
    (safe : j.cleanStrip o i 1 c t)
    (start : c+2*j.s.high ≤ v) (stop : w ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ u ∈ Set.Icc v w, viewed j.A (pitch j o i) u := by
  have floor : 2*j.s.high ≤ v := le_add_self.trans start
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v w) :
      viewed j.A (pitch j o k) y := by
    intro u before seen
    change y < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans range.1).trans_lt seen))
    have near : Stage.around i 1 k :=
      ⟨by have : 1 ≤ 1 := by decide
          omega,by have : 1 ≤ 1 := by decide
                   omega⟩
    have since : c ≤ u := by
      have pos := Damage.positive j.s
      have low := range.1
      rify at pos start seen low ⊢;linarith only [pos,start,seen,low]
    have guard := safe k near u ⟨since,before.trans (range.2.trans stop)⟩
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩
  have left : 0 < i := lt_of_le_of_lt (Nat.zero_le _) mid.1
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,clearAt i (by omega)⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
  · intro y range _
    exact clearAt i (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ (by omega) y range

variable {e : j.New} {r : Soundings.Row j e} {D : Bool}

def sidePitch (s : Level) (D : Bool) (i : ℕ) :=
  Dusk.Bulk s i ∧ (if D then i+1100 ≤ s.Q/2 else s.Q/2+1100 ≤ i)

theorem twoPoints (j : MachineStage g) (on : k < j.s.Q)
    (side : sector j.s o (pitch j o k) D) :
    ∃ i, sidePitch j.s D i ∧ sidePitch j.s D (i+400) ∧ k ≤ i+3000 ∧ i ≤ k+3000 := by
  obtain ⟨m,eq,_,hs⟩ := side
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have same : (k:ℤ) = m :=
    mul_right_cancel₀ pos.ne' (add_left_cancel (show o+(k:ℤ)*j.s.B = o+m*j.s.B from eq))
  subst m
  have q := stockWidth j
  unfold Twelve.center at hs
  cases D
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    refine ⟨min (k+1200) (j.s.Q-1500),?_⟩
    simp only [sidePitch,Dusk.Bulk,Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte] at hs
    refine ⟨max (k-1600) 1000,?_⟩
    simp only [sidePitch,Dusk.Bulk, ↓reduceIte]
    omega

theorem cleanSpot (r : Soundings.Row j e) (on : k < j.s.Q)
    (side : sector j.s r.o (pitch j r.o k) D) :
    ∃ i, sidePitch j.s D i ∧ k ≤ i+3500 ∧ i ≤ k+3500 ∧
      ∀ m : ℕ, |(m:ℤ)-i| ≤ 151 → ¬ Shoal.scar r (pitch j r.o m) := by
  obtain ⟨i,L,R,lo,hi⟩ := twoPoints j on side
  by_cases good : ∀ m : ℕ, |(m:ℤ)-i| ≤ 151 → ¬ Shoal.scar r (pitch j r.o m)
  · exact ⟨i,L,by omega,by omega,good⟩
  push Not at good
  obtain ⟨n,nd,ns⟩ := good
  refine ⟨i+400,R,by omega,by omega,?_⟩
  intro m md ms
  have bad := Shoal.width (Shoal.thin_at r)
    (x:=pitch j r.o m) (y:=pitch j r.o n)
    ⟨_,ms,by rw [sub_self,abs_zero];positivity⟩ ⟨_,ns,by rw [sub_self,abs_zero];positivity⟩
  change |r.o+(m:ℤ)*j.s.B-(r.o+(n:ℤ)*j.s.B)| < 21*(j.s.B:ℤ) at bad
  rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at bad
  exact bad.not_ge (mul_le_mul_of_nonneg_right (by rw [abs_le] at nd md;exact le_trans (by omega) (le_abs_self _)) (by positivity))


theorem across (init : j.startBirth) (r : Soundings.Row j e)
    (on : k < j.s.Q) (side : sector j.s r.o (pitch j r.o k) D)
    (stage : e.a+20*j.s.high ≤ u)
    (time : u+10000*j.s.high = r.z) (lo : r.z ≤ v)
    (hi : v ≤ r.z+24000000000*j.s.high) (byT : v ≤ r.T)
    (heat : Onset.fullHeat j r.o v) (all : cohort j.r j.h r.o b) :
    ∃ m < j.s.Q, sector j.s r.o (pitch j r.o m) D ∧ k ≤ m+5000 ∧ m ≤ k+5000 ∧
      ∃ t ∈ Set.Icc u (u+4*j.s.high), belonging j.A r.o (pitch j r.o m) t ∧
          j.s.Q ≤ 9*Phase.phase j (pitch j r.o m) t := by
  obtain ⟨i,⟨bulk,sideI⟩,le,ge,safe⟩ := cleanSpot r on side
  have q := Debit.broadWidth j
  have h := Damage.positive j.s
  have inside := bulk
  unfold Dusk.Bulk at inside
  obtain ⟨c,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ u by
    rify at h stage ⊢;linarith only [h,stage,NNReal.coe_nonneg e.a])
  rw [add_comm] at eq
  have cells (y : ℤ) (placed : ∃ n, y = pitch j r.o n)
      (close : |y-pitch j r.o i| ≤ 150*(j.s.B:ℤ)) :
      Seventeen.Locus.Column j.A y u v ∧ ∀ z ∈ Set.Icc u v, viewed j.A y z := by
    obtain ⟨n,rfl⟩ := placed
    change |r.o+(n:ℤ)*j.s.B-(r.o+(i:ℤ)*j.s.B)| ≤ 150*(j.s.B:ℤ) at close
    rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at close
    have near : |(n:ℤ)-i| ≤ 150 :=
      le_of_mul_le_mul_right close (by exact_mod_cast (limits j.s).2.1)
    rw [abs_le] at near
    refine collarColumn (c:=c) (t:=v) (by unfold Stage.inside;omega) ?_ eq.ge le_rfl
    intro l around z date
    unfold Stage.around at around
    have entry := Sprout.stamped all (show l < j.s.Q by omega)
    refine Shoal.checked (r:=r) entry ?_ (date.2.trans byT) (.inl (safe l (by rw [abs_le];omega)))
    have low := date.1
    change e.a+10*j.s.high < z
    rify at stage eq h low ⊢;linarith only [stage,eq,h,low]
  have cost : v ≤ u+30000000000*j.s.high := by
    rify at hi h time ⊢;linarith only [hi,h,time]
  have slice : Slice j r.o (pitch j r.o i) u v :=
    ⟨init,cost,fun y pos d => (cells y pos d).2⟩
  obtain ⟨mem,far⟩ := heat i bulk
  obtain ⟨y,dist,z,range,cover,bound⟩ := middle i slice (fun y p => (cells y p.1 p.2).1)
    mem (le_self_add.trans (time.le.trans lo)) (by omega)
  obtain ⟨m,small,rfl⟩ := Cradle.Splice.spot cover
  change |r.o+(m:ℤ)*j.s.B-(r.o+(i:ℤ)*j.s.B)| ≤ 150*(j.s.B:ℤ) at dist
  rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at dist
  have near : |(m:ℤ)-i| ≤ 150 :=
    le_of_mul_le_mul_right dist (by exact_mod_cast (limits j.s).2.1)
  rw [abs_le] at near
  refine ⟨m,small,⟨m,rfl,?_,?_⟩,by omega,by omega,z,range,cover,by omega⟩
  · unfold innerAddr;omega
  · unfold Twelve.center
    cases D <;> simp only [Bool.false_eq_true, ↓reduceIte] at sideI ⊢ <;> omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Debit.Peel
