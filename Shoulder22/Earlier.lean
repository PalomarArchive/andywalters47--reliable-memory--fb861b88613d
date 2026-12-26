module

public import Shoulder22.Pin
public import Cone22.Visible
public import Recent22.Meter

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


theorem Cluster.recentFloor (cluster : Cluster j o c v X h)
    (init : j.startBirth) (last : RecentStamp j o c v) : 4*j.s.high < c := by
  by_contra! small
  have size := (stages j.s).1
  obtain ⟨i,on,far,_⟩ := shortBridge j o X 0 (by omega)
  let y := Splice.pitch j o i
  have mem : (j.data y c).kind = .member := (last.stamp.1.2.2.2 i on).2
  have cone : FirstHue.cone j y 7 c := by
    intro x dist t endAt
    apply Fourteen.cover
    rintro q _ high ⟨z,whereZ,bad⟩
    change |x-y| ≤ (7:ℤ)*j.s.B at dist
    have box := Ten.in_I.mp whereZ
    change 10*x-31*(j.s.B:ℤ) ≤ 10*z ∧ 10*z < 10*x+41*(j.s.B:ℤ) at box
    have near : |z-y| ≤ 12*(j.s.B:ℤ) := by
      rw [abs_le] at dist ⊢;omega
    have lo : c < q+8*j.s.high := small.trans_lt
      ((mul_lt_mul_of_pos_right (by norm_num : (4:Time) < 8) (positive j.s)).trans_le le_add_self)
    exact cluster.far_safe on far near lo
      (high.trans (add_le_add_left (endAt.trans last.strict.le) _)) bad
  have big : 7+1 < j.s.U := by
    have paid := (funds j).cover
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  have early : c < ((7+1:ℕ):Time)*j.s.low := by
    have ratio := (limits j.s).2.2.2.2
    have pos := (limits j.s).2.2.1
    rify at small ratio pos ⊢
    linarith only [small,ratio,pos]
  have alive : j.present y c := (last.stamp.1.2.2.2 i on).1
  have germ := Splice.young j init big cone early alive (by rw [mem];decide)
  exact Kind.noConfusion (mem.symm.trans germ.1)

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r q : Time}
    {i k n p : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Recent
structure Route (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b : Time) : Prop where
  init : j.startBirth
  last : RecentStamp j e.x c e.v ∨ (c = bookStart j e.v ∧ c+132*Blank.cycleCost j ≤ b)
  cluster : Cluster j e.x c e.v X z
  owner : LastOwner (g:=g) j e.x x b e.v
  late : c < b
namespace Route
variable (route : Route j e c X z x b)
include route

omit route in
theorem now (e : j.New) : cohort j.r j.h e.x e.v :=
  e.cap.1.2.2

theorem earlyFloor : 4*j.s.high < c := by
  rcases route.last with last|⟨eq,_⟩
  · exact route.cluster.recentFloor route.init last
  rw [eq]
  exact Blank.book_floor j e.v

theorem recent : e.v ≤ c+2*j.s.next.high := by
  rcases route.last with last|⟨eq,_⟩
  · exact last.recent
  rw [eq]
  exact Blank.book_recent j e.v


theorem gap : c+600*halfRead j.s < b := by
  rcases route.last with last|⟨_,past⟩
  case inr =>
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    have fee := Blank.reserveCost j
    rify at pos size fee past ⊢
    linarith only [pos,size,fee,past]
  by_contra! short
  have on : 0 < j.s.Q := by have := stockWidth j;omega
  exact route.owner.1.2 _ c route.late (by rw [mul_assoc];exact short)
    (Sprout.stamped last.stamp.1.2.2 on)

theorem prePaid {p : Time} (start : c+10*j.s.high ≤ a) (stop : p ≤ e.v) (fee : p+20*j.s.high ≤ z)
    (span : p ≤ a+reachSpan j.s) : PaidRow (g:=g) j e.x a p := by
  obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans route.earlyFloor.le)
  rw [add_comm] at eq
  have dry := (route.cluster.pre stop fee).dry eq.symm le_rfl
  have low : l ≤ c := le_self_add.trans eq.ge
  exact (checked_from dry).paid ((add_le_add_left low _).trans start) le_rfl
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans start)) span


/-- A switch seen from the earlier observation alone. No post-island separation. -/
theorem changeAt (date : w+200000*j.s.high = b) (soon : h < w+(j.s.compute:Time)*j.s.low)
    (floor : 2*j.s.high ≤ w) (seen : viewed j.A (pitch j e.x i) t)
    (site : i < j.s.Q) (start : w < t) (cone : arrives j.s p i t h)
    (fired : switch j.h (pitch j e.x i) t)
    (before : ∀ u, w ≤ u → u < t → ∀ n < j.s.Q, arrives j.s p n u h →
      Meter (a:=Ribbon.receiver305 g) j e.x n w u) :
    Meter (a:=Ribbon.receiver305 g) j e.x i w t := by
  intro mem
  let a := Ribbon.receiver305 g
  let o := e.x
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have cost : b ≤ w+600*(j.s.Q:Time)*j.s.high := by
    unfold halfRead at size
    rify at date size pos ⊢; linarith only [date,size,pos]
  have absent : ∀ y, ¬belonging j.A o y w := by
    intro u
    apply route.owner.1.2 u w _ cost
    rify at pos date ⊢; linarith only [pos,date]
  have after : b ≤ t := by
    by_contra! bad
    exact route.owner.1.2 _ t bad (cost.trans (add_le_add_left start.le _)) mem
  let x := pitch j o i
  have now : (j.data x t).kind = .member := mem.2
  have active : (j.data x t).kind.live := by rw [now];trivial
  have vis := (seen t le_rfl (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt start) fired
  have occupied : j.M.L.present (j.h x z) := by
    by_contra empty
    have born : Ten.birth j.M.L j.h x t :=
      ⟨(a.design.present _ _).mpr active.1,j.h x z,
        ⟨z,interval.1,fun _ l r => throughout j.ground.regular.right interval l.le r⟩,empty⟩
    have late : j.M.P.upper < t :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans
        floor |>.trans_lt start
    have latent := (Stage.initialized (Stage.late_valid late vis born) born).1
    exact Kind.noConfusion (now.symm.trans latent)
  obtain ⟨q,zq,lag,short,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied vis
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  have constant : holdsUntil j.A x q t := fun v range =>
    (throughout j.ground.regular.right interval (zq.le.trans range.1) range.2).trans same.symm
  have eq : j.h x (max w z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) (max_lt start interval.1)
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have law := j.table funds
  by_cases live : (j.data x q).kind.live
  case neg =>
    have wq : w ≤ q := by
      change t < q+j.s.high at short
      rify at date after short pos ⊢; linarith only [date,after,short,pos]
    rcases law.inward (x:=x) (u:=q) (t:=t) call constant live active (.inr now) with germ|⟨k,grant⟩
    · exact Kind.noConfusion (germ.1.symm.trans now)
    obtain ⟨_,base,kind,age⟩ := grant.copy law rfl
    have source : belonging j.A o (Gap15.near j.A x k) q :=
      ⟨base.trans mem.1,kind.trans mem.2⟩
    have past := sideCredit cone lag (before q wq qt) source
    have cost : posAge j (Gap15.near j.A (pitch j e.x i) k) q = posAge j x t := congrArg Fin.val age
    erw [cost] at past
    exact past.trans qt.le
  rcases law.switch _ _ (Table.vertical (A:=j.A) (x:=x) (u:=q) (t:=t) call live active) with stay|cut
  · have old : (j.data x q).kind = .member := stay.1.trans now
    have oldAtQ : belonging j.A o x q := by
      refine ⟨?_,old⟩
      change x - (j.A.F (j.A.h x q)).addr.val*j.s.B = o
      rw [stay.2]
      exact mem.1
    have oldAtZ : belonging j.A o x z := by
      change Twelve.origin x (j.data x z).core.val.toHead = o ∧ (j.data x z).kind = .member
      unfold Stage.data;rw [←same];exact oldAtQ
    have wz : w < z := by
      by_contra! atMost
      apply absent x
      rw [max_eq_left atMost] at eq
      change Twelve.origin x (j.data x w).core.val.toHead = o ∧ (j.data x w).kind = .member
      unfold Stage.data;rw [eq];exact oldAtZ
    have past := before z wz.le interval.1 i site (cone.earlier interval.1.le) oldAtZ
    have all := before q (wz.trans zq).le qt
    have prior := all i site (cone.earlier qt.le) oldAtQ
    have young : posAge j x q < j.s.compute := by
      have b := prior.trans_lt (qt.le.trans_lt (cone.date.trans_lt soon))
      by_contra! bad
      exact b.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad) zero_le) _)
    have less : posAge j x q < j.s.U-1 := by
      have := half j.s
      omega
    have bound : posAge j x t ≤ posAge j x q+1 :=
      earlyHeight j (j.physical _ _ _ call) old (youngSide soon cone lag all oldAtQ)
        less now
    have age : posAge j x q = posAge j x z :=
      congrArg (fun c => (j.cell c).2.core.val.age.val) same
    have last : z+j.s.low ≤ t :=
      Fourteen.lower j.ground.tests atZ interval occupied (own_guard _ vis)
    rw [age] at bound
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr bound) zero_le) w) ?_
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left past _).trans last
  have zero : posAge j (pitch j e.x i) t = 0 := (finish_survives cut active).2.1
  erw [zero,Nat.cast_zero,zero_mul,add_zero]
  exact start.le

theorem sight (short : h ≤ z+100000000000000*j.s.high) (read : h ≤ e.v)
    (mid : Stage.inside j.s p 1000000000000000)
    (safe : j.cleanStrip e.x p 1000000000000000 c e.v)
    (on : i < j.s.Q) (start : c+10*j.s.high ≤ t)
    (cone : arrives j.s p i t h) : viewed j.A (pitch j e.x i) t := by
  have stop := cone.date.trans read
  by_cases covered : Stage.around p 999999999999999 i
  · have inside : Stage.inside j.s i 1 := by
      unfold Stage.inside at mid ⊢;unfold Stage.around at covered;omega
    have area : j.cleanStrip e.x i 1 c e.v := fun l near =>
      safe l (by unfold Stage.around at covered near ⊢;omega)
    exact (Cone.unitColumn inside area ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 10) zero_le) _).trans start) stop).2 t ⟨le_rfl,le_rfl⟩
  have fee := Impact.widePrice j covered (by unfold Stage.around;omega) short cone
  exact ((route.prePaid start stop fee le_self_add).check i on _ (by simp)).2 t ⟨le_rfl,le_rfl⟩

theorem meter (date : w+200000*j.s.high = b) (read : h ≤ e.v)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (short : h ≤ z+100000000000000*j.s.high)
    (mid : Stage.inside j.s p 1000000000000000)
    (safe : j.cleanStrip e.x p 1000000000000000 c e.v)
    (site : i < j.s.Q) (start : w ≤ t) (cone : arrives j.s p i t h) :
    Meter (a:=Ribbon.receiver305 g) j e.x i w t := by
  have entry : c+10*j.s.high ≤ w := by
    have size := Glass.Barrier.huge j
    have gap := route.gap
    have pos := Damage.positive j.s
    rify at date gap size pos ⊢; linarith only [date,gap,size,pos]
  have floor : 2*j.s.high ≤ w :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans entry)
  let o := e.x
  let a := Ribbon.receiver305 g
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases step : w < v
    · have paid : Meter (a:=a) j o i w v := by
        have seen := route.sight short read mid safe site (entry.trans step.le) (cone.earlier vt)
        refine route.changeAt date soon floor seen site step (cone.earlier vt) sw ?_
        intro y lo hi k on inside
        obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
        have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
        exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh) (i:=k) (t:=y) on lo inside le_rfl
      change Twelve.origin x (j.cell (j.h x t)).2.core.val.toHead = o ∧
        (j.cell (j.h x t)).2.kind = .member →
          w+((j.cell (j.h x t)).2.core.val.age.val:Time)*j.s.low ≤ t
      change j.h x t = j.h x v at same
      rw [same]
      exact fun h => (paid h).trans vt
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
      exact step (wr.trans_le (last _ rt atR))
    intro cur
    have old : belonging j.A e.x x w := by
      change Twelve.origin x (j.data x w).core.val.toHead = e.x ∧ (j.data x w).kind = .member
      unfold Stage.data
      rw [←held]
      exact cur
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    refine (route.owner.1.2 x w ?_ ?_ old).elim
    · rify at date pos ⊢;linarith only [date,pos]
    rw [mul_assoc]
    change b ≤ w+600*halfRead j.s
    rify at date pos size ⊢;linarith only [date,pos,size]


/-- At an intermediate read on the actual path, one unaffected occupied pitch is young.
The final read may be arbitrarily late relative to the hit. -/
theorem low (date : w+200000*j.s.high = b) (read : h ≤ e.v)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (short : h ≤ z+100000000000000*j.s.high)
    (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (site : i < j.s.Q) (start : w ≤ h) (young : 8*h ≤ 8*w+halfRead j.s)
    (alive : belonging j.A e.x (pitch j e.x i) h) :
    4*posAge j (pitch j e.x i) h + 8000000000048 ≤ j.s.Q := by
  have seen := route.meter date read soon short mid safe site start (by simp [arrives]) alive
  change w+(posAge j (pitch j e.x i) h:Time)*j.s.low ≤ h at seen
  have tight := (limits j.s).2.2.2.2
  have size : 160000000000000000*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le
  have pos := Damage.positive j.s
  unfold halfRead at young size
  suffices (4*(posAge j (pitch j e.x i) h:Time)+8000000000048)*j.s.high ≤ (j.s.Q:Time)*j.s.high by
    exact_mod_cast le_of_mul_le_mul_right this pos
  have bound := mul_le_mul_of_nonneg_left tight (show (0:Time) ≤ posAge j (pitch j e.x i) h from zero_le)
  rify at seen young bound size pos ⊢; linarith only [seen,young,bound,size,pos]

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
