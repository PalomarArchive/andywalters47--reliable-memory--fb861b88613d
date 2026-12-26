module

public import Phase22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}

def dist {s : Level} (x : Age s) : ℕ := min x.val (s.U-x.val)
def phase (j : MachineStage g) (x : ℤ) (a : Time) : ℕ := dist (atCell j.A ⟨x,a⟩).age

theorem charge {s : Level} {m n : Age s} (t : |Fourteen.offset m n| ≤ 1) :
    dist n ≤ dist m+1 := by
  have l := long_age s
  have : NeZero s.U := ⟨by omega⟩
  have r : Fourteen.offset n m = - Fourteen.offset m n := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have z : ((Fourteen.offset m n:ℤ):ZMod s.U) =
        (n.val:ZMod s.U) - (m.val:ZMod s.U) := (Eight.representative _).2.2
    rw [abs_le] at t
    exact ⟨by rw [Int.cast_neg,z,neg_sub], ⟨by omega, by omega⟩⟩
  have back : |Fourteen.offset n m| ≤ 1 := by rw [r,abs_neg]; exact t
  have a := ordinary_upper t
  have b := ordinary_upper back
  unfold reverseCut at *
  unfold dist
  omega

theorem piece (run : MemberRun j.A x a b) (span : b ≤ a+10000000000*j.s.high) :
    phase j x b ≤ phase j x a + 20000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=10000000000) (by simpa using span)
  let p (i : ℕ) := phase j x (grid.date i)
  have up (i : ℕ) (l : i ≤ grid.n) : p i ≤ p 0 + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p (i+1) ≤ p i + 1 := charge (j.pin_step run grid l)
      omega
  have fin := up grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega


structure Slice (j : MachineStage g) (o X : ℤ) (u v : Time) : Prop where
  birth : j.startBirth
  span : v ≤ u+10000000000*j.s.high
  seen : ∀ x, (∃ k, x = pitch j o k) → |x-X| ≤ 43*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u v, viewed j.A x t

theorem onLine (m : belonging j.A o x t) : ∃ k, x = pitch j o k := by
  obtain ⟨i,_,rfl⟩ := Cradle.Splice.spot m
  exact ⟨i,rfl⟩

theorem Slice.price (read : Slice j o X u v) (atX : |x-X| ≤ 43*(j.s.B:ℤ))
    (start : u ≤ a) (order : a ≤ b) (stop : b ≤ v)
    (live : ∀ z ∈ Set.Icc a b, belonging j.A o x z) :
    phase j x b ≤ phase j x a + 20000000002 := by
  have run : Seventeen.MemberRun j.A x a b := by
    refine ⟨j.ground,order,fun z t => (live z t).2,?_⟩
    intro z hz
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact (read.seen _ (onLine (live z hz)) atX z ⟨start.trans hz.1,hz.2.trans stop⟩ z le_rfl
      (lt_add_of_pos_right _ pos)).2
  exact piece run (stop.trans (read.span.trans (add_le_add_left start _)))

theorem Slice.path (read : Slice j o X u v) {y z : Event}
    (p : Seventeen.Locus.Path j.A u o y z n) (endAt : z.t ≤ v)
    (cost : |z.x-X| + (n:ℤ)*j.s.B ≤ 43*(j.s.B:ℤ)) :
    phase j z.x z.t ≤ phase j y.x y.t + n*20000000002 := by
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
    have eq : phase j (Gap15.near j.A x dir) r = phase j x s :=
      congrArg dist (step.grant.copy (j.table (Sprout.funds j)) col.width).2.2.2
    change phase j (Gap15.near j.A x dir) r ≤ _ at prev
    change phase j x t ≤ _
    omega

theorem conversion (read : Slice j o X u v) (atX : |x-X| ≤ 43*(j.s.B:ℤ))
    (start : u ≤ c) (stop : b ≤ v) (soon : c ≤ b)
    (old : belonging j.A o x b) (off : (atCell j.A ⟨x,c⟩).kind ≠ .member)
    (held : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind.live)
    (home : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind = .member → belonging j.A o x z) :
    phase j x b ≤ 20000000002 := by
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
  have zero : phase j x ((k:Time)+1) = 0 := by
    change min (posAge j x ((k:Time)+1)) _ = 0
    rw [reset,zero_min]
  rwa [zero,zero_add] at fee

/-- If a member at one of the pitches of a real birth has already visited the
    middle of the clock, follow it through an arbitrary sequence of grants.
    No assumption of youth on the way, or of quiet outside the local band. -/
theorem middle {j : MachineStage g} (e : j.New) {u v : Time} (i : ℕ)
    (read : Slice j e.x (pitch j e.x i) u v)
    (cols : ∀ y, ((∃ k, y = pitch j e.x k) ∧ |y-pitch j e.x i| ≤ 43*(j.s.B:ℤ)) → Seventeen.Locus.Column j.A y u v)
    (mem : belonging j.A e.x (pitch j e.x i) v) (ord : u ≤ v)
    (large : 1000000000000 < phase j (pitch j e.x i) v) :
    ∃ y, |y-pitch j e.x i| ≤ 43*(j.s.B:ℤ) ∧
      ∃ z ∈ Set.Icc u (u+4*j.s.high), belonging j.A e.x y z ∧
        phase j (pitch j e.x i) v ≤ phase j y z + 1000000000000 := by
  have funds := Sprout.funds j
  have law := j.protocol funds
  have paid : v ≤ u+reachSpan j.s := by
    refine read.span.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := Frontier.reach_modulus j.s; omega : 10000000000 ≤ 10000000*j.s.Q)
  have lag := paid.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders
    (P:={y | (∃ k, y = pitch j e.x k) ∧ |y-pitch j e.x i| ≤ 43*(j.s.B:ℤ)}) cols mem ord le_rfl (within_J lag) slack
  have nothing : k.paid = 0 := by
    by_contra! nz
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (1:Time) ≤ k.paid := by exact_mod_cast (show 1 ≤ k.paid by omega)
    exact (beforeRelease j.s).not_ge ((le_mul_of_one_le_left zero_le one).trans
      (bad.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
  have len : k.length ≤ 43 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rwa [nothing,zero_mul,add_zero,show healSpan = 43 by decide] at h
  have d : |k.old.x-pitch j e.x i| ≤ 43*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have bound := read.path k.trace le_rfl (by
    dsimp only;rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  change phase j (pitch j e.x i) v ≤ phase j k.old.x k.old.t + k.length*20000000002 at bound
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


theorem block {g : Goal} (r : MachineStage g) (X : ℤ) (spanB : t ≤ a+reachSpan r.s)
    (funds : funded r.s) (cover : ∀ y, Near r.s X y 700 →
      Seventeen.Locus.Column r.A y a t ∧ ∀ z ∈ Set.Icc a t, viewed r.A y z)
    (pointed : Near r.s X y 43)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u) (wait : u+90000*r.s.high ≤ t)
    (mem : belonging r.A o y u) (close : |y-x| ≤ 163*(r.s.B:ℤ)) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have dist : i ≤ 163 := by
    have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
    change |Nineteen.place r.s o k - x| ≤ _ at close
    rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
    have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
      |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 163*(r.s.B:ℤ)) pos
    cases j <;> simp [sign] at mul <;> omega
  have charge : oldLag r.s i ≤ 90000*r.s.high := by
    unfold oldLag
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 90000 by omega)) zero_le
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have new : Near r.s X (Nineteen.place r.s o k - (n:ℤ)*sign j*r.s.B) 700 := by
      obtain ⟨v,lim,init⟩ := pointed
      refine ⟨v-(n:ℤ)*sign j,?_,?_⟩
      · rw [abs_le] at lim ⊢; cases j <;> simp [sign] <;> omega
      · unfold pitch at init; rw [init];ring
    exact cover _ new
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table funds) r.orders (realClock r)
    (actualPurge r) inspected spanB path stock room past
    ((add_le_add_right charge _).trans wait) le_rfl
  exact ((bank.1 u past le_rfl).1.former mem.2)

theorem point (on : ∃ k, y = pitch j o k) (price : |y-pitch j o i| ≤ 43*(j.s.B:ℤ)) :
    Near j.s (pitch j o i) y 43 := by
  obtain ⟨k,rfl⟩ := on
  have d : pitch j o k = pitch j o i + ((k:ℤ)-i)*j.s.B := by unfold pitch Nineteen.place;ring
  refine ⟨(k:ℤ)-i,?_,d⟩
  rw [d,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)] at price
  exact le_of_mul_le_mul_right price (by exact_mod_cast (limits j.s).2.1)

theorem corridor {j : MachineStage g} (e : j.New) (i : ℕ)
    (init : j.startBirth) (ed : Edition (g:=g) j e.x i a w e.v)
    (first : a+100004*j.s.high ≤ u)
    (before : u ≤ v) (live : v ≤ e.v) (late : v ≤ u+9000000000*j.s.high)
    (mem : belonging j.A e.x (pitch j e.x i) v)
    (deep : 1000000000000 < phase j (pitch j e.x i) v) :
    RimTests j.A e.x (pitch j e.x i) true u v := by
  let Y := pitch j e.x i
  have pos := Damage.positive j.s
  have au : a ≤ u := le_self_add.trans first
  have inner (k : ℕ) (cap : k ≤ 120) :
      Near j.s Y ((ray j.s Y true).place k) 700 := by
    exact ⟨k*sign true,by simp [sign]; omega,rfl⟩
  have localPoint (x : ℤ) (atSite : ∃ k, x = pitch j e.x k)
      (cost : |x-Y| ≤ 43*(j.s.B:ℤ)) : Near j.s Y x 700 := by
    obtain ⟨d,lim,rfl⟩ := point (i:=i) atSite cost
    exact ⟨d,by omega,rfl⟩
  refine ⟨⟨(i:ℤ),rfl,?_,?_⟩,before,late.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),?_,?_,?_⟩
  · have h := ed.right
    change innerAddr j.s i; unfold innerAddr
    unfold Twelve.center at h
    omega
  · change (i:ℤ)+200 ≤ Twelve.center j.s; have := ed.right; omega
  · exact fun k cap => sectionOf (ed.stretch.sc _ (inner k cap)).1 au live
  · exact fun k cap z h => (ed.stretch.sc _ (inner k cap)).2.1 z ⟨au.trans h.1,h.2.trans live⟩
  intro k cap r date;dsimp only;intro home stock
  let d := r-100000*j.s.high
  have dr : d+100000*j.s.high = r :=
    tsub_add_cancel_of_le (le_add_self.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) a).trans (first.trans (le_self_add.trans date.1))))
  have rd : d ≤ r := le_self_add.trans dr.le
  have ad : a+j.s.high < d := by
    have ur : u ≤ r := le_self_add.trans date.1
    rify at dr pos first ur ⊢
    linarith only [dr,pos,first,ur]
  have ad' := le_self_add.trans ad.le
  have fee : v ≤ d+10000000000*j.s.high := by
    have ur : u ≤ r := le_self_add.trans date.1
    rify at dr pos ur late ⊢
    linarith only [dr,pos,ur,late]
  have scan : Slice j e.x Y d v :=
    ⟨init,fee,fun x on h z hz => (ed.stretch.sc _ (localPoint _ on h)).2.1 z
      ⟨ad'.trans hz.1,hz.2.trans live⟩⟩
  obtain ⟨y,near,z,stamp,owner,_⟩ := middle e i scan
    (fun x h => sectionOf (ed.stretch.sc _ (localPoint _ h.1 h.2)).1 ad' live)
    mem (rd.trans date.2) deep
  have atY : Near j.s Y y 43 := point (i:=i) (onLine owner) near
  have price : z+90000*j.s.high ≤ r := by
    have bound := stamp.2
    rify at bound dr pos ⊢
    linarith only [bound,dr,pos]
  refine block j Y (ed.stretch.span _ (inner k cap) r (date.2.trans live) home stock) (Sprout.funds j)
    (fun x h => ⟨(ed.stretch.sc x h).1.short (date.2.trans live),fun p atP =>
      (ed.stretch.sc x h).2.1 p ⟨atP.1,atP.2.trans (date.2.trans live)⟩⟩)
    atY home stock (ad.trans_le stamp.1) price owner ?_
  have c := (rim_inspect j.s (y:=Y) (dir:=true) cap).1
  have tri := abs_sub_le y Y ((ray j.s Y true).place k)
  rw [abs_sub_comm Y] at tri
  have small : (k:ℤ)*j.s.B ≤ 120*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  exact tri.trans ((add_le_add near (c.trans small)).trans (by ring_nf;exact le_rfl))

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
