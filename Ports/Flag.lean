module

public import Ports.Latch

/-! CLAUDE_1, 23 December 2026. §§19.3, 20.2, 20.4. The two side flags. Each side has three spatial votes and one
tally before the first pass. A strike can spoil one vote at most, and one of the three control sites at most. So if
two surviving control sites hold one flag in their closed latches, every undamaged pass reads that flag, wherever
the strike falls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
open Loading.Adj Live.Parity.Height
open Live.Parity Deposit.Charge.Any Legal
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r : Fin 3} {i n m : ℕ} {s : Six.Schedule e} {t u v : Time} {d b : Bool}

/-- Two of the three control sites. -/
def TwoSites (s : Level) (P : ℕ → Prop) : Prop :=
  (P (RelayVote.left s.Q) ∧ P (RelayVote.mid s.Q)) ∨ (P (RelayVote.left s.Q) ∧ P (RelayVote.right s.Q)) ∨
    (P (RelayVote.mid s.Q) ∧ P (RelayVote.right s.Q))

theorem TwoSites.imp {s : Level} {P R : ℕ → Prop} (h : TwoSites s P) (f : ∀ i, P i → R i) : TwoSites s R := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨f _ a,f _ b⟩
  · exact .inr (.inl ⟨f _ a,f _ b⟩)
  exact .inr (.inr ⟨f _ a,f _ b⟩)

theorem majority_two {x y z : Bool} (h : (x = b ∧ y = b) ∨ (x = b ∧ z = b) ∨ (y = b ∧ z = b)) :
    Live.majority x y z = b := by
  revert h
  cases x <;> cases y <;> cases z <;> cases b <;> decide

/-- A column away from the strike is one member run through the whole window. -/
theorem column_of (s : Six.Schedule e) (cap : captures j.r j.h e.y e.u) (on : i < j.s.Q)
    (mid : Stage.inside j.s i Curtain.radius) (safe : j.cleanStrip e.y i Curtain.radius e.u e.v) :
    Column e s i := by
  have band := fun v d => Curtain.priorStand s.above (funded j) mid safe cap (v:=v) d
  obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
    (safe.sub (by decide) le_rfl s.above.date.2) s.above.date.1 (fun v d => (band v d).1)
  exact ⟨on,(cap.2.1 e.u le_rfl le_self_add).1,life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩

/-- One strike misses two of the three control sites. -/
theorem two_columns (s : Six.Schedule e) (cap : captures j.r j.h e.y e.u) : TwoSites j.s (Column e s) := by
  obtain ⟨z,safe⟩ := safe_columns e
  obtain ⟨l,m,h⟩ := Adj.locations (s:=j.s)
  have big := s.above.core.size
  have rad : Curtain.radius = 1000000063 := rfl
  have keep : ∀ i, Stage.inside j.s i Curtain.radius →
      (i + Curtain.radius < z ∨ z + 59 + Curtain.radius < i) → i < j.s.Q → Column e s i := fun i a b on =>
    column_of s cap on a (safe i a b)
  have il : Stage.inside j.s (RelayVote.left j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.left; omega
  have im : Stage.inside j.s (RelayVote.mid j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.mid; omega
  have ir : Stage.inside j.s (RelayVote.right j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.right; omega
  have pick : ((RelayVote.left j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.left j.s.Q) ∧
        (RelayVote.mid j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.mid j.s.Q)) ∨
      ((RelayVote.left j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.left j.s.Q) ∧
        (RelayVote.right j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.right j.s.Q)) ∨
      ((RelayVote.mid j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.mid j.s.Q) ∧
        (RelayVote.right j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.right j.s.Q)) := by
    unfold RelayVote.left RelayVote.mid RelayVote.right
    omega
  rcases pick with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨keep _ il a l,keep _ im b m⟩
  · exact .inr (.inl ⟨keep _ il a l,keep _ ir b h⟩)
  exact .inr (.inr ⟨keep _ im a m,keep _ ir b h⟩)

/-- What two surviving control sites held in their closed latches for one side. -/
def Tagged (e : j.RecoveryWindow) (s : Six.Schedule e) (d b : Bool) : Prop :=
  TwoSites j.s fun i => Column e s i ∧ ∃ v, Closed e s i v ∧ ((Post.memory j e.y i v).latch.port d).adj = b

/-- One paid member step acts on a rail by the order its calendar issues. -/
theorem order_step {x y : j.L.S} {cmd : Act} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member) (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)
    (addr : (j.cell x).2.core.val.addr.val = i) (on : i < j.s.Q) (own : Pulse.own n)
    (late : j.s.compute ≤ (j.cell x).2.core.val.age.val)
    (cap : (j.cell x).2.core.val.age.val + 1 < j.s.process)
    (ops : sets ((localVisit j.s i).compute (Live.clock j.s (j.cell x).2.core.val.age.val)) n cmd) :
    ∃ I : Ten.Input View, I.center.old = Caller.bank (Ribbon.receiver305 g).frame j.n x ∧
      (Caller.bank (Ribbon.receiver305 g).frame j.n y).narrow n =
        actBit (Live.Caller.PulseIO.operand I)
          ((Caller.bank (Ribbon.receiver305 g).frame j.n x).narrow n) cmd := by
  obtain ⟨z,adv,mem,_,site,age,old,rows⟩ :=
    (Banks.Patch.update (Ribbon.receiver305 g) j paid member still early addr on (funded j)).rows
  have tap : n < Live.Ribbon.count := by
    have := Pulse.bound own;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  have step := assigned (s:=j.s) z adv (Access.utility j.s.next) mem
    (by rw [age];exact late) (by rw [age];exact cap) own (cmd:=cmd) (by rw [site,age];exact ops)
  refine ⟨z,old,(rows n tap).trans (step.trans ?_)⟩
  rw [old]

/-- A rail that no order touches between two dates of a surviving column stays. -/
theorem Column.hold (c : Column e s i) (own : Pulse.own n) (date : t ∈ Set.Ico e.u s.summit)
    (tv : t ≤ v) (last : v < s.summit) (late : j.s.compute ≤ heightAt j e.y i t)
    (cap : heightAt j e.y i v + 1 < j.s.process)
    (ops : ∀ z, heightAt j e.y i t ≤ z → z ≤ heightAt j e.y i v →
      sets ((localVisit j.s i).compute (Live.clock j.s z)) n .keep) :
    (Post.memory j e.y i v).narrow n = (Post.memory j e.y i t).narrow n := by
  have big := compute_big j
  have life := c.run.1.during date.1 tv last.le
  have keep := Crossing.localTrace (a:=Ribbon.receiver305 g) (j:=j) (o:=e.y) (i:=i)
    (fun _ m => m.narrow n = (Crossing.memory (Ribbon.receiver305 g) j e.y i t).narrow n)
    life (fun w h => c.run.2.1 w ⟨date.1.trans h.1,h.2.trans_lt last⟩) rfl (by
      intro a z ha hz _ auth _ ih
      have da : a ∈ Set.Ico e.u s.summit := ⟨date.1.trans ha.1,ha.2.trans last⟩
      have low := c.up date (by omega) ha.1 da.2.le
      have top := c.up da (by omega) ha.2.le last.le
      obtain ⟨_,_,eq⟩ := order_step auth (life.live a ⟨ha.1,ha.2.le⟩) (life.live z hz) (c.run.2.1 a da)
        (c.position da) c.on own (late.trans low) ((Nat.add_le_add_right top 1).trans_lt cap) (ops _ low top)
      exact eq.trans ih)
  exact keep

/-- Every age from Compute on is first reached by a physical call. -/
theorem Column.reach (c : Column e s i) (date : v ∈ Set.Ico e.u s.summit) (lo : j.s.compute ≤ n)
    (hi : n ≤ heightAt j e.y i v) : ∃ t, Beat e s i n t ∧ t ≤ v := by
  have big := compute_big j
  have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  have on := c.on
  have size := s.above.core.size
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
  have smallAge : (stateRow j.r j.h e.y e.u s.pivot).age.val + 4223 ≤ j.s.Q := s.above.start
  have low : heightAt j e.y i e.u < n-1 := by
    change (stateRow j.r j.h e.y e.u i).age.val < _
    omega
  have life := c.run.1.during le_rfl date.1 date.2.le
  obtain ⟨q,x,l,r,call,pre,post,_⟩ := sourceAt life
    (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    (n-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro a k l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) a life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) low
    (show n-1 < heightAt j e.y i v by omega)
  exact ⟨x,⟨⟨(l.trans call.before).le,r.trans_lt date.2⟩,post.trans (by omega),
    q,l,call,(congrArg Nat.succ pre).trans (by omega)⟩,r⟩

/-- From Compute on, a closed column shows the flag its latch closed with. -/
theorem Column.shows (c : Column e s i) (z : Closed e s i v) (date : t ∈ Set.Ico e.u s.summit)
    (late : j.s.compute ≤ heightAt j e.y i t) :
    ((Post.memory j e.y i t).latch.port d).adj = ((Post.memory j e.y i v).latch.port d).adj := by
  have big := compute_big j
  have vt : v ≤ t := by
    by_contra! early
    have := c.up date (by omega) early.le z.date.2.le
    have := z.young
    omega
  rw [c.latch z vt date.2]

/-! ### One vote -/

/-- One vote slot of the idle quarter on an undamaged strip. -/
structure Slotted (e : j.RecoveryWindow) (s : Six.Schedule e) (m : ℕ) (lo hi : Time) : Prop where
  left : Gate e s.pivot s.summit (j.s.compute+m*slotLong j.s+60*j.s.Q) lo
  right : Gate e s.pivot s.summit (flagStart j.s m+349*j.s.Q) hi
  pass : Passage j e.y lo hi s.pivot 0

theorem slot_ages (j : Stage (Assembly.receiver.design g) g.val) (hm : m < 8) :
    flagStart j.s m = j.s.compute+m*slotLong j.s+120*j.s.Q ∧
    flagStart j.s m+347*j.s.Q ≤ enter j.s ∧ slotLong j.s = 467*j.s.Q := by
  obtain ⟨total,_⟩ := slotBudget (s:=j.s) (funded j)
  have long : slotLong j.s = 120*j.s.Q+347*j.s.Q := rfl
  have gap : (localVisit j.s 0).gap = 120*j.s.Q := rfl
  have last := Nat.mul_le_mul_right (slotLong j.s) (show m+1 ≤ 8 from hm)
  rw [Nat.succ_mul] at last
  refine ⟨by unfold flagStart;omega,?_,by omega⟩
  unfold flagStart enter
  omega

/-- At least two of the three votes of each side run on an undamaged strip. -/
theorem two_votes (s : Six.Schedule e) (d : Bool) :
    ∃ skip : Fin 3, ∀ z, z ≠ skip → ∃ lo hi, Slotted e s (4*d.toNat+z.val) lo hi := by
  have room := funded j
  have size := s.above.core.size
  have dn := Bool.toNat_le d
  have ends : enter j.s + 4*j.s.Q ≤ j.s.growing := by
    have a := idleRoom (s:=j.s) room
    have pos := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have paid : 4 ≤ j.s.plan.R * j.s.next.P :=
      le_trans (by omega : 4 ≤ j.s.plan.R) (Nat.le_mul_of_pos_right _ pos)
    have later : j.s.process + 4*j.s.Q ≤ j.s.growing := Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _
    omega
  have dates (z : Fin 3) : ∃ lo hi,
      Gate e s.pivot s.summit (j.s.compute+(4*d.toNat+z.val)*slotLong j.s+60*j.s.Q) lo ∧
      Gate e s.pivot s.summit (flagStart j.s (4*d.toNat+z.val)+349*j.s.Q) hi ∧
      lo + 62000000*j.s.high < hi := by
    obtain ⟨a,b,c⟩ := slot_ages j (m:=4*d.toNat+z.val) (by omega)
    obtain ⟨lo,left⟩ := s.above.pass room (n:=j.s.compute+(4*d.toNat+z.val)*slotLong j.s+60*j.s.Q)
      (by omega) (by omega)
    obtain ⟨hi,right⟩ := s.above.pass room (n:=flagStart j.s (4*d.toNat+z.val)+349*j.s.Q)
      (by omega) (by omega)
    exact ⟨lo,hi,left,right,Gate.distant s.above left right (by omega)⟩
  choose lo hi runs using dates
  have far : Twenty.separated j.s (fun z => Six.padded j.s (lo z) (hi z)) := by
    apply Six.spaced (j:=j)
    intro x y lt a da b db
    refine Six.far s.above (runs x).2.1 (runs y).1 ?_ da db
    obtain ⟨p,_,c⟩ := slot_ages j (m:=4*d.toNat+x.val) (by omega)
    have step := Nat.mul_le_mul_right (slotLong j.s)
      (show 4*d.toNat+x.val+1 ≤ 4*d.toNat+y.val from by have : x.val < y.val := lt;omega)
    rw [Nat.succ_mul] at step
    omega
  obtain ⟨skip,both⟩ := Twenty.good_two j.r j.h e.guarded far
  refine ⟨skip,fun z ne => ⟨lo z,hi z,(runs z).1,(runs z).2.1,?_⟩⟩
  obtain ⟨left,right,span⟩ := runs z
  have dry : ¬risk e (lo z) (hi z) := by
    rintro ⟨w,hit,a,b⟩
    exact Set.disjoint_left.mp (both z ne) (show w ∈ Six.padded j.s (lo z) (hi z) from ⟨a,b⟩) hit
  have lt := lt_of_le_of_lt le_self_add span
  have strip := (Gate.sound s.above room left right lt dry).1
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  refine ⟨strip,room,le_trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 62000000)) _) span.le,?_⟩
  intro x on
  have bound : heightAt j e.y x (lo z) ≤ heightAt j e.y s.pivot (lo z) + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows (lo z) ⟨le_rfl,lt.le⟩).2.1 pos x on (by omega) (by omega)
  rw [left.age] at bound
  obtain ⟨a,b,c⟩ := slot_ages j (m:=4*d.toNat+z.val) (by omega)
  have open' := (interval j.s 0 room).2.2.1
  have reset : resetAge j.s 0 = j.s.compute + 2*Eval.unit j.s := by simp [resetAge,Wave.origin]
  have ent : enter j.s = j.s.compute + Eval.unit j.s := rfl
  omega

/-- **One undamaged vote carries the flag to every surviving column.** -/
theorem Slotted.counted {lo hi : Time} (a : Slotted e s m lo hi) (hm : m < 8) (vote : m%4 ≠ 3)
    (side : slotSide m = d) (tags : Tagged e s d b) (c : Column e s i)
    (x : Beat e s i (flagStart j.s m+347*j.s.Q) t) :
    (Post.memory j e.y i t).narrow (2*Slot.flagCheck (m%4)) = b := by
  have size := s.above.core.size
  have big := compute_big j
  have on := c.on
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  obtain ⟨st,en,lg⟩ := slot_ages j hm
  obtain ⟨q,uq,call,age⟩ := x.rose
  have order : lo ≤ hi := le_self_add.trans a.pass.time
  have dq : q ∈ Set.Ico e.u s.summit := ⟨uq.le,call.before.trans x.date.2⟩
  have low : ∀ i < j.s.Q, heightAt j e.y i lo + 7000 < flagStart j.s m := by
    intro y hy
    have bound : heightAt j e.y y lo ≤ heightAt j e.y s.pivot lo + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q) (a.pass.strip.rows lo ⟨le_rfl,order⟩).2.1 pos y hy
        (by omega) (by omega)
    rw [a.left.age] at bound
    omega
  have high : flagStart j.s m+347*j.s.Q < heightAt j e.y i hi := by
    have bound : heightAt j e.y s.pivot hi ≤ heightAt j e.y i hi + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q) (a.pass.strip.rows hi ⟨order,le_rfl⟩).2.1 on s.pivot pos
        (by omega) (by omega)
    rw [a.right.age] at bound
    omega
  have inside : q ∈ Set.Icc lo hi := by
    constructor
    · by_contra! bad
      have := c.up dq (by omega) bad.le a.left.hi.le
      have := low i on
      omega
    by_contra! bad
    have := c.up ⟨a.right.lo.le,a.right.hi⟩ (by omega) bad.le dq.2.le
    omega
  have small : Slot.flagCheck (m%4) < 25 := by unfold Slot.flagCheck;omega
  obtain ⟨v₁,v₂,v₃,h₁,h₂,h₃,out⟩ := Loading.Adj.physical (by unfold Live.Ribbon.adj;omega) a.pass low
    (votePerforms (Ribbon.receiver305 g) j a.pass hm vote) i on q inside age
  have seen {x k : ℕ} {v : Time} (h : Column e s x ∧ ∃ v, Closed e s x v ∧
        ((Post.memory j e.y x v).latch.port d).adj = b)
      (at' : spotted j e.y lo hi (flagStart j.s m) x k v) (kp : 0 < k) :
      Loading.Adj.laneAt j e.y (fun z => ((Caller.bank (Ribbon.receiver305 g).frame j.n z).latch.port (slotSide m)).adj)
        x v = b := by
    obtain ⟨c',w,z,eq⟩ := h
    have late := at'.2
    rw [side]
    exact (c'.shows z (d:=d) ⟨a.left.lo.le.trans at'.1.1,at'.1.2.trans_lt a.right.hi⟩ (by omega)).trans eq
  have value : (Post.memory j e.y i q).narrow (2*Slot.flagCheck (m%4)) = b := by
    refine out.trans (majority_two ?_)
    rcases tags with ⟨p,r⟩|⟨p,r⟩|⟨p,r⟩
    · exact .inl ⟨seen p h₁ (by omega),seen r h₂ (by omega)⟩
    · exact .inr (.inl ⟨seen p h₁ (by omega),seen r h₃ (by unfold RelayVote.right;omega)⟩)
    exact .inr (.inr ⟨seen p h₂ (by omega),seen r h₃ (by unfold RelayVote.right;omega)⟩)
  have auth : Ten.allowed j.M.L j.M.Tr (j.h (point j e.y i) q) (j.h (point j e.y i) t) :=
    ⟨_,rfl,call.called⟩
  obtain ⟨start,early,_,job⟩ := flagsScheduled (s:=j.s) (k:=347*j.s.Q-1) (funded j) i hm (by omega)
    (show heightAt j e.y i q = flagStart j.s m+(347*j.s.Q-1) by omega)
  have quiet : RelayVote.operation (rowNeed j.s i m (347*j.s.Q-1)) =
      RelayVote.hold (2*Slot.flagCheck (m%4)) := by
    rw [voteOrder _ _ _ vote]
    unfold RelayVote.gate RelayVote.hold
    split_ifs <;> first | rfl | omega
  have own : Pulse.own (2*Slot.flagCheck (m%4)) := by unfold Pulse.own;omega
  have fine := idleRoom (s:=j.s) (funded j)
  obtain ⟨I,old,eq⟩ := order_step (n:=2*Slot.flagCheck (m%4)) (cmd:=RelayVote.hold (2*Slot.flagCheck (m%4)))
    auth (c.run.1.live q ⟨dq.1,dq.2.le⟩) (c.run.1.live t ⟨x.date.1,x.date.2.le⟩) (c.run.2.1 q dq)
    (c.position dq) on own start (by change heightAt j e.y i q + 1 < _;omega) (by
      have := setsOfRow j.s i m (347*j.s.Q-1)
      rw [quiet,slotOut,ite_eq_right vote] at this
      change sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) _ _
      rw [job]
      exact this)
  refine eq.trans (Eq.trans ?_ value)
  change Live.Caller.PulseIO.operand I (none,2*Slot.flagCheck (m%4)) = _
  rw [Live.Caller.PulseIO.ground I own rfl,old]
  rfl

/-! ### The tally and the passes -/

theorem slot_of {x y : ℕ} (hx : x < 8) (l : flagStart j.s x+347*j.s.Q ≤ y) :
    x+1 ≤ (y-j.s.compute)/slotLong j.s := by
  obtain ⟨a,_,c⟩ := slot_ages j hx
  have size := (stages j.s).1
  rw [Nat.le_div_iff_mul_le (by omega),Nat.succ_mul]
  omega

theorem slot_to {x y : ℕ} (hx : x < 8) (l : j.s.compute ≤ y) (h : y < flagStart j.s x+347*j.s.Q) :
    (y-j.s.compute)/slotLong j.s ≤ x := by
  obtain ⟨a,_,c⟩ := slot_ages j hx
  have size := (stages j.s).1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
  omega

/-- The slot of the tally of one side. -/
def tallySlot (d : Bool) : ℕ := 4*d.toNat+3

/-- **After its tally a surviving column holds the flag.** -/
theorem Column.tallied (c : Column e s i) (tags : Tagged e s d b)
    (x : Beat e s i (flagStart j.s (tallySlot d)+347*j.s.Q) t) :
    (Post.memory j e.y i t).narrow (rowRail d) = b := by
  have dn := Bool.toNat_le d
  have hn : tallySlot d < 8 := by unfold tallySlot;omega
  have rem : tallySlot d%4 = 3 := by unfold tallySlot;omega
  have size := s.above.core.size
  have big := compute_big j
  have on := c.on
  obtain ⟨st,en,lg⟩ := slot_ages j hn
  have fine := idleRoom (s:=j.s) (funded j)
  obtain ⟨q,uq,call,age⟩ := x.rose
  have dq : q ∈ Set.Ico e.u s.summit := ⟨uq.le,call.before.trans x.date.2⟩
  obtain ⟨skip,votes⟩ := two_votes s d
  have check (z : Fin 3) (ne : z ≠ skip) :
      (Post.memory j e.y i q).narrow (2*Slot.flagCheck z.val) = b := by
    obtain ⟨lo,hi,a⟩ := votes z ne
    have hx : 4*d.toNat+z.val < 8 := by omega
    have xr : (4*d.toNat+z.val)%4 = z.val := by omega
    have xs : slotSide (4*d.toNat+z.val) = d := by
      unfold slotSide
      have := z.isLt
      cases d
      · exact decide_eq_false (by simp only [Bool.toNat_false];omega)
      exact decide_eq_true (by simp only [Bool.toNat_true];omega)
    obtain ⟨sx,_,_⟩ := slot_ages j hx
    have step := Nat.mul_le_mul_right (slotLong j.s) (show 4*d.toNat+z.val+1 ≤ tallySlot d by unfold tallySlot;omega)
    rw [Nat.succ_mul] at step
    obtain ⟨v,beat,vq⟩ := c.reach dq (n:=flagStart j.s (4*d.toNat+z.val)+347*j.s.Q) (by omega) (by omega)
    have value := a.counted hx (by omega) xs tags c beat
    rw [xr] at value
    refine (c.hold (n:=2*Slot.flagCheck z.val) (by unfold Pulse.own Slot.flagCheck;omega) beat.date vq dq.2
      (by rw [beat.age];omega) (by omega) ?_).trans value
    intro y l top
    rw [beat.age] at l
    refine idleKeep (s:=j.s) (by omega) (by omega) i (fun _ => ?_)
    have p := slot_of (j:=j) hx l
    have p' := slot_to (j:=j) (x:=tallySlot d) (y:=y) hn (by omega) (by omega)
    generalize (y-j.s.compute)/slotLong j.s = w at p p'
    unfold tallySlot at p'
    unfold slotOut
    split
    · unfold Slot.flagCheck Slot.flag;omega
    unfold Slot.flagCheck;omega
  have auth : Ten.allowed j.M.L j.M.Tr (j.h (point j e.y i) q) (j.h (point j e.y i) t) :=
    ⟨_,rfl,call.called⟩
  obtain ⟨start,early,_,job⟩ := flagsScheduled (s:=j.s) (k:=347*j.s.Q-1) (funded j) i hn (by omega)
    (show heightAt j e.y i q = flagStart j.s (tallySlot d)+(347*j.s.Q-1) by omega)
  have side : slotSide (tallySlot d) = d := by cases d <;> rfl
  have out : 2*slotOut (tallySlot d) = rowRail d := by
    rw [slotOut,ite_eq_left rem,side]
    rfl
  have own : Pulse.own (rowRail d) := by unfold Pulse.own Adj.rowRail Slot.flag;omega
  obtain ⟨I,old,eq⟩ := order_step (n:=rowRail d) (cmd:=RelayVote.ballot)
    auth (c.run.1.live q ⟨dq.1,dq.2.le⟩) (c.run.1.live t ⟨x.date.1,x.date.2.le⟩) (c.run.2.1 q dq)
    (c.position dq) on own start (by change heightAt j e.y i q + 1 < _;omega) (by
      have := setsOfRow j.s i (tallySlot d) (347*j.s.Q-1)
      rw [out,tallyOrder _ _ _ rem] at this
      change sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) _ _
      rw [job]
      exact this)
  refine eq.trans ?_
  have read (z : Fin 3) : Live.Caller.PulseIO.operand I (none,2*Slot.flagCheck z.val) =
      (Post.memory j e.y i q).narrow (2*Slot.flagCheck z.val) := by
    rw [Live.Caller.PulseIO.ground I (by unfold Pulse.own Slot.flagCheck;omega) rfl,old]
    rfl
  change Live.majority (Live.Caller.PulseIO.operand I (none,2*Slot.flagCheck (0 : Fin 3).val))
    (Live.Caller.PulseIO.operand I (none,2*Slot.flagCheck (1 : Fin 3).val))
    (Live.Caller.PulseIO.operand I (none,2*Slot.flagCheck (2 : Fin 3).val)) = b
  rw [read,read,read]
  apply majority_two
  by_cases h₀ : (0 : Fin 3) = skip
  · subst h₀
    exact .inr (.inr ⟨check 1 (by decide),check 2 (by decide)⟩)
  by_cases h₁ : (1 : Fin 3) = skip
  · subst h₁
    exact .inr (.inl ⟨check 0 (by decide),check 2 (by decide)⟩)
  exact .inl ⟨check 0 h₀,check 1 h₁⟩

/-- A surviving column shows the flag at the start of every undamaged pass. -/
theorem Column.flagged (c : Column e s i) (tags : Tagged e s d b) (p : Record e r) (ok : fitsSix e s r p) :
    p.vote.tagAt d i = b := by
  have dn := Bool.toNat_le d
  have hn : tallySlot d < 8 := by unfold tallySlot;omega
  have size := (stages j.s).1
  have big := compute_big j
  obtain ⟨st,en,lg⟩ := slot_ages j hn
  have la := p.run.launch i c.on
  have cap := (interval j.s r (funded j)).2.2.1
  have top : heightAt j e.y i (p.run.boot i) + 1 < j.s.process := by rw [la.post];omega
  have ready : enter j.s ≤ heightAt j e.y i (p.run.boot i) := by
    refine le_trans ?_ ((Nat.le_succ _).trans la.post.ge)
    unfold enter resetAge Wave.origin
    omega
  have date : (p.run.boot i : Time) ∈ Set.Ico e.u s.summit := by
    constructor
    · refine (s.compute r).left.lo.le.trans ?_
      rw [← ok.2.1]
      exact le_self_add.trans la.warm.le
    have := (s.compute r).right.hi
    rw [← ok.2.2.1] at this
    exact la.ends.trans_lt this
  obtain ⟨t,beat,before⟩ := c.reach date (n:=flagStart j.s (tallySlot d)+347*j.s.Q) (by omega) (by omega)
  have mark : OnRow (rowRail d) := by unfold Legal.OnRow Adj.rowRail Slot.flag;omega
  refine (c.hold (n:=rowRail d) (by unfold Pulse.own Adj.rowRail Slot.flag;omega) beat.date before date.2
    (by rw [beat.age];omega) top ?_).trans (c.tallied tags beat)
  intro y l _
  rw [beat.age] at l
  by_cases early : y < enter j.s
  · refine idleKeep (s:=j.s) (by omega) early i (fun few => ?_)
    have p := slot_of (j:=j) hn l
    generalize (y-j.s.compute)/slotLong j.s = w at p few
    unfold tallySlot at p
    unfold slotOut slotSide Adj.rowRail
    cases d
    · simp only [Bool.toNat_false] at p
      split
      · rw [decide_eq_true (by omega : 4 ≤ w)]
        decide
      unfold Slot.flagCheck Slot.flag;omega
    simp only [Bool.toNat_true] at p
    omega
  exact rowAfter mark c.on (Ribbon.receiver305 g).scale (not_lt.mp early)

/-- **Every undamaged pass reads the flag that two surviving control sites closed with.** -/
theorem Tagged.pin (tags : Tagged e s d b) (p : Record e r) (ok : fitsSix e s r p) : p.vote.pin d = b := by
  unfold Shelter.Any.Record.pin
  apply majority_two
  rcases tags.imp (fun i h => h.1.flagged tags p ok) with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Tagged.pin
