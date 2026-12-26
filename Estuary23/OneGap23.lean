module

public import Cont.Younger
public import Estuary23.SealVote23
public import Estuary23.PayWindow23
public import Estuary23.NearPrice23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.FlagOwner
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.QuietFlag
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T v u : Time} {N : ℕ}


theorem warm_owner {D : Bool} (dry : j.clearBand o d T)
    (warm : d+10*j.s.high ≤ b) (owner : LastOwner (g:=g) j o X b T)
    (here : belonging j.A o x T) (flag : (j.data x T).core.val.growing D = true) :
    b+12000000000*halfRead j.s < T := by
  by_contra! stay
  let N := 100000000000*j.s.Q
  have hi : 100000000001 ≤ j.s.plan.R :=
    (by decide : 100000000001 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ p))
  have k : 0 < j.s.plan.K := by exact j.s.plan.positive
  have r := Nat.mul_le_mul_right (j.s.next.P*j.s.Q) (Nat.le_mul_of_pos_left j.s.plan.R k)
  have q := (stages j.s).1
  have left : N < j.s.process := by unfold N Level.process Level.compute;rw [←mul_assoc,←mul_assoc] at r;omega
  have right : j.s.process+N < j.s.U := by unfold N Level.U Level.stop Level.growing;omega
  have cost : T < b+N*(j.s.low/4) := by
    apply lt_of_le_of_lt stay
    apply add_lt_add_right
    have rat := (limits j.s).2.2.2.2
    have l := (limits j.s).2.2.1
    have size : (0:Time) < j.s.Q := by exact_mod_cast (show 0 < j.s.Q by omega)
    unfold halfRead N
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rify at rat l size ⊢
    nlinarith
  have test := episode dry owner.1 warm left right N le_rfl T x le_rfl
    (owner.2.1.trans le_self_add) cost here
  exact Bool.false_ne_true ((test.2 D).symm.trans flag)

end
end Gacs.Paper.Frontier.Cradle.Glass.FlagOwner

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.WindowCost Stage.Pending WorkBand WorkBand.Cycle
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x y : ℤ} {T z : Time} {d : Bool}

theorem afterRefined (init : j.startBirth) (survey : Survey j e)
    (side : o = Ten.shift e.x (!d) j.s.next.B)
    (prior : T < e.v)
    (mem : belonging j.A o y T)
    (flag : (j.data y T).core.val.growing d = true)
    (loc : j.reach o x) (fault : j.h x z ∈ j.L.L.bad)
    (start : e.a < z+3*j.s.high) (debt : e.v ≤ z+j.s.next.high)
    (space : z+500*halfRead j.s ≤ T)
    (allDry : ∀ c, captures j.r j.h o c → 3*j.s.high ≤ c →
      j.clearBand o (leadIn j.s c) (max (c+j.s.next.high) e.v) →
      c ≤ T → T ≤ c+j.s.next.high →
      (∃ u, Newborn.ArmAt j e (!d,u)) ∧ standing j.r j.h o e.v) :
    ((∃ u, Newborn.ArmAt j e (!d,u)) ∧ standing j.r j.h o e.v) ∨
    ((∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h o c) ∧
      ∀ X b, LastOwner (g:=g) j o X b T → b < z+2000018*j.s.high) := by
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Tide.high_pos j
  let C := e.v+j.s.next.high-3*j.s.high
  let D := z+18*j.s.high
  have ec : C+3*j.s.high=e.v+j.s.next.high :=
    tsub_add_cancel_of_le ((by
      rify at fee wide pos ⊢; linarith only [fee,wide,pos] : 3*j.s.high ≤ j.s.next.high).trans le_add_self)
  have thru : e.v ≤ C := by
    apply le_of_add_le_add_right (a:=3*j.s.high)
    rw [ec]
    exact add_le_add_right (by rify at fee wide pos ⊢; linarith only [fee,wide,pos]) _
  have near : |o-e.x| ≤ (j.s.next.B:ℤ) := by
    rw [side]
    cases d <;> simp [Ten.shift]
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand o e.a e.a C := by
    apply j.flank_watch e.wideAt near
    · rify at fee wide pos ⊢; linarith only [fee,wide,pos]
    rw [ec]
    rify at right ⊢; linarith only [right]
  have dt : D ≤ T := by unfold D;rify at space pos wide ⊢;linarith only [space,pos,wide]
  have endAt := prior.le.trans thru
  have strike : j.strike o e.a C x z :=
    ⟨loc,start,le_self_add.trans (dt.trans (endAt.trans le_self_add)),fault⟩
  have clear : j.clearBand o D C := by
    intro p h t lo hi bad
    have hd : e.a ≤ D := by
      unfold D; rify at start pos ⊢;linarith only [start,pos]
    have bad' : j.strike o e.a C p t := ⟨h,hd.trans_lt lo,hi,bad⟩
    have close := (j.near_hit guard strike bad').2.1
    unfold D at lo
    rify at close lo ⊢; linarith only [close,lo]
  by_cases ok : ((∃ u, Newborn.ArmAt j e (!d,u)) ∧ standing j.r j.h o e.v)
  · exact .inl ok
  have none (c : Time) (at₀ : z+21*j.s.high ≤ c) (ct : c ≤ T)
      (cv : c+3*j.s.high ≤ e.v) (stamp : captures j.r j.h o c) : False := by
    have low : D+3*j.s.high ≤ c := by
      unfold D; rify at at₀ ⊢;linarith only [at₀]
    have high : c+j.s.next.high ≤ C := by
      apply le_of_add_le_add_right (a:=3*j.s.high)
      rw [ec,add_right_comm]
      exact add_le_add_left cv _
    have good : j.clearBand o (leadIn j.s c) (max (c+j.s.next.high) e.v) :=
      fun p h t l u => clear p h t ((le_tsub_of_add_le_right low).trans_lt l)
        (u.trans (add_le_add_left (max_le high thru) _))
    have fresh : T ≤ c+j.s.next.high :=
      prior.le.trans (debt.trans (add_le_add_left (le_self_add.trans at₀) _))
    exact ok (allDry c stamp (le_add_self.trans low) good ct fresh)
  refine .inr ⟨none,?_⟩
  intro X b owner
  by_contra! fresh
  have dry : j.clearBand o D T := fun p h t l u => clear p h t l (u.trans (add_le_add_left endAt _))
  have warm : D+10*j.s.high ≤ b := by
    unfold D;rify at fresh pos ⊢;linarith only [fresh,pos]
  have earlier := FlagOwner.warm_owner dry warm owner mem flag
  have space : D+10*j.s.high+12000000000*halfRead j.s ≤ T :=
    (add_le_add_left warm _).trans earlier.le
  have stats := survey d y X b D T prior.le (side ▸ mem) flag (side ▸ dry) space (side ▸ owner)
  have old := stats.1
  obtain ⟨t,⟨bt,te⟩,cand,_⟩ := stats.2.1 (b+1203*halfRead j.s)
    (by unfold D; rify at fresh pos wide ⊢;linarith only [fresh,pos,wide])
    (by rify at wide pos ⊢;linarith only [wide,pos])
    (by rify at old wide pos ⊢;linarith only [old,wide,pos])
  have cost : t+3*j.s.high ≤ T := by
    rify at te old pos wide ⊢;linarith only [te,old,pos,wide]
  have tt := le_self_add.trans cost
  have own : LastOwner (g:=g) j o X b t :=
    ⟨owner.1,(le_self_add.trans bt),fun p w h => owner.2.2 p w (h.trans tt)⟩
  have after : D+2000000*j.s.high ≤ b := by
    unfold D; rify at fresh ⊢;linarith only [fresh]
  have row : cohort j.r j.h o t := by rw [side]; exact cand.2.2
  obtain ⟨c,bc,ct,stamp,_⟩ := Recent.youngHome init dry own after bt tt row
  exact none c (le_trans (by rify at pos ⊢;linarith only [pos] : z+21*j.s.high ≤ z+2000018*j.s.high)
    (fresh.trans bc)) (ct.le.trans tt) ((add_le_add_left ct.le _).trans (cost.trans prior.le)) stamp

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor


namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

open Stage.PaidWing

private theorem timelyWindow (tie : Tie j) (x : ℤ)
    (ready : 10*j.s.high ≤ a) (date : w = a+4200*halfRead j.s)
    (last : w < e.v) (early : e.v ≤ a+reachSpan j.s)
    (qt : Quiet j.s j.L j.h x a e.v)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (home : Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = e.x)
    (growth : (atCell j.A ⟨x,w⟩).kind = .growth d)
    (dry : j.clearBand (Ten.shift e.x (!d) j.s.next.B) (w-4000000000000*halfRead j.s) w) :
    let o := Ten.shift e.x (!d) j.s.next.B
    ∃ T y, T ≤ w ∧ e.v ≤ T+4000000000000*halfRead j.s ∧
      belonging j.A o y T ∧ j.s.process+4*j.s.Q < (j.data y T).core.val.age.val ∧
      (j.data y T).core.val.growing d = true ∧
      (j.data y T).core.val.color = (atCell j.A ⟨x,w⟩).color := by
  let o := Ten.shift e.x (!d) j.s.next.B
  have room := Assembly.receiver.room g
  have p := Damage.positive j.s
  have H := Span.wide j
  have bill := passage_room j.s room
  have early₀ : e.a+j.s.next.high < e.v := e.late
  have warm : 2*j.s.high ≤ a := by rify at ready p ⊢; linarith only [ready,p]
  have short : e.v ≤ w+10000000*halfRead j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring] at early
    exact early.trans (add_le_add_left (le_self_add.trans date.ge) _)
  obtain ⟨r,eq⟩ := exists_add_of_le (show 267*j.s.high ≤ w by
    rify at date H p ready ⊢;linarith only [date,H,p,ready])
  rw [add_comm] at eq
  have seen : a+j.s.high < r := by
    rify at date H p eq ⊢;linarith only [date,H,p,eq]
  have q : Quiet j.s j.L j.h x a w := fun z dist t l h =>
    qt z dist t l (h.trans (add_le_add_left last.le _))
  obtain ⟨past,_,k,raw,color⟩ := prePay (j:=j) (g:=g) q warm seen eq.symm
    (last.le.trans early) stock growth
  obtain ⟨l,paid,after,lead⟩ := highMargin (s:=j.s) (k:=j.s.U-1-(15000000*j.s.Q+801)) room (le_add_self.trans early₀.le) short eq.symm (by omega)
  have now : resident j.r j.h o ⟨x,r⟩ := by
    refine ⟨past.live,?_,?_⟩
    · change (atCell j.A ⟨x,r⟩).kind ≠ .germ; simp [k]
    · change x = o + (atCell j.A ⟨x,r⟩).addr.val*j.s.B
      have law := j.legal_read x w
      have loc := rawArm (s:=j.s) (q:=(atCell j.A ⟨x,w⟩).toHead) (d:=d) (z:=x) law growth
      change x = Ten.shift (Twelve.colony x (atCell j.A ⟨x,w⟩).toHead) (!d) j.s.next.B +
        (atCell j.A ⟨x,w⟩).addr.val*j.s.B at loc
      rw [raw];rw [home] at loc; exact loc
  have low₀ : j.s.U-1-(15000000*j.s.Q+801)+3 ≤ j.s.U := by
    have := vastEnd j.s room
    have := (stages j.s).1
    omega
  have old₀ : j.s.U-1-(15000000*j.s.Q+801) ≤ (headAt j.r j.h ⟨x,r⟩).age.val := Nat.sub_le_iff_le_add.mpr past.age
  obtain ⟨a₀,A⟩ := exists_add_of_le (show 4000000000000*halfRead j.s ≤ w from le_add_self.trans lead)
  rw [add_comm] at A
  obtain ⟨u,U⟩ := exists_add_of_le (show 3000000000000*halfRead j.s ≤ w from le_add_self.trans after)
  rw [add_comm] at U
  have begin : w-4000000000000*halfRead j.s ≤ a₀ := tsub_le_iff_right.mpr A.le
  have dry' : j.clearBand o a₀ w :=
    fun z pos v h y => dry z pos v (begin.trans_lt h) y
  obtain ⟨y₀,t₀,near₀,tr₀,pre,tag₀⟩ := SteadyBirth.eased (Ridge.Sprout.funds j) dry' now (D:=d)
    (dye:=(atCell j.A ⟨x,w⟩).color) ⟨color,.inl k⟩ paid low₀ old₀
    (by rify at eq A p H ⊢;linarith only [eq,A,p,H]) (le_self_add.trans eq.ge)
  have ready₀ : a₀+4*j.s.high ≤ u := by
    rify at A U p H ⊢;linarith only [A,U,p,H]
  have long : WingLine.due j (u+534*halfRead j.s) < t₀ := by
    unfold WingLine.due EarlyStrip.margin
    rw [show (splitSpan j.s:Time)*j.s.high = 2000000000000*halfRead j.s by
      unfold splitSpan halfRead;push_cast;ring]
    rify at eq U p H near₀ ⊢;linarith only [eq,U,p,H,near₀]
  obtain ⟨T,⟨lo,up⟩,y,h⟩ := toMargin tie (Ridge.Sprout.funds j) dry'
    (le_of_add_le_add_right (lead.trans A.le)) long (tr₀.trans (le_self_add.trans eq.ge))
    (D:=d) (dye:=(atCell j.A ⟨x,w⟩).color) (x:=y₀) tag₀ pre ready₀ (le_of_add_le_add_right (after.trans U.le))
  refine ⟨T,y,up,?_,h⟩
  rify at U lo short H p ⊢;linarith only [U,lo,short,H,p]


open Harbor Stage.WindowCost Stage.Pending WorkBand

theorem oneGap (tie : Tie j) (init : j.startBirth) (there : j.U.L.present e.read) (other : ¬RecentGerm j e)
    {x : ℤ} {b : Time} (owner : LastOwner (g:=g) j e.x x b e.v)
    (short : e.v ≤ b+9000000*halfRead j.s)
    (survey : Survey j e)
    (paid : ∀ d T q S, armSignal j e d T q → e.a ≤ S →
      j.clearBand (Ten.shift e.x (!d) j.s.next.B) S T →
      S+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s → settled j e d)
    (reach : ∀ d T q c, armSignal j e d T q →
      captures j.r j.h (Ten.shift e.x (!d) j.s.next.B) c → 3*j.s.high ≤ c →
      j.clearBand (Ten.shift e.x (!d) j.s.next.B) (leadIn j.s c) (max (c+j.s.next.high) e.v) →
      c ≤ T → T ≤ c+j.s.next.high → settled j e d) :
    (∃ d, settled j e d) ∨ notYet j e b := by
  obtain ⟨i,site,part,safe⟩ := Tide.wideQuarter j e
  have gap₀ : e.a+j.s.next.high < e.v := e.late
  have fee₀ := passage_room j.s (Assembly.receiver.room g)
  have many := Tide.large_half j
  have pos₀ := Tide.high_pos j
  have ready (a : Time) (p : e.v ≤ a+reachSpan j.s) : e.a+10*j.s.high ≤ a := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring] at p
    rify at p fee₀ gap₀ many pos₀ ⊢;linarith only [p,fee₀,gap₀,many,pos₀]
  obtain ⟨P,W,k,first,eq,old,room,on,inside,qt,stock,home,pre,hue⟩ :=
    rootPocket init (e:=e) there owner short site
      (fun y h _ _ after => (safe y (by unfold Tide.pocketAt;omega)).inside
        (ready _ after) le_rfl)
  let y := Nineteen.place j.s e.x k
  let l := atCell j.A ⟨y,W⟩
  have lateCell : W < e.v := by
    have charge : 0 < halfRead j.s := lt_of_lt_of_le
      (mul_pos (by norm_num) (Tide.high_pos j)) (Tide.large_half j)
    exact (lt_add_of_pos_right _ (mul_pos (by norm_num) charge)).trans_le (old.le.trans owner.2.1)
  rcases pre with g₀|⟨d,kind⟩
  · apply False.elim
    apply other
    refine ⟨P,W,k,first,eq,lateCell.le,room,on,qt.inside le_rfl lateCell.le,stock,g₀.1,?_⟩
    have addr : Twelve.index l.toHead = l.addr.val :=
      Int.emod_eq_of_lt g₀.2.1 g₀.2.2
    have bal : e.x + (k:ℤ)*j.s.B - l.addr.val*j.s.B = e.x := by
      rw [←addr]; exact home
    have bpos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    apply mul_right_cancel₀ bpos.ne'
    change l.addr.val*j.s.B = (k:ℤ)*j.s.B
    omega
  have color : l.color = e.read.2.1.core.val.color := hue
  let o := Ten.shift e.x (!d) j.s.next.B
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Tide.high_pos j
  have gap : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have money : j.s.next.high ≤ e.v+9000000000000000000000*halfRead j.s :=
    (le_add_self.trans gap.le).trans le_self_add
  obtain ⟨S,exp⟩ := exists_add_of_le money
  rw [add_comm _ S] at exp
  have left : e.a ≤ S := by
    rify at exp gap pos wide ⊢;linarith only [exp,gap,pos,wide]
  have band : S+4000000000000*halfRead j.s ≤ W := by
    rify at fee exp short old pos wide ⊢;linarith only [fee,exp,short,old,pos,wide]
  have cw : S ≤ W-4000000000000*halfRead j.s := le_tsub_of_add_le_right band
  have fromClear (h : j.clearBand o (W-4000000000000*halfRead j.s) W) :
      ∃ T q, T ≤ W ∧ armSignal j e d T q ∧ e.v ≤ T+4000000000000*halfRead j.s := by
    obtain ⟨T,z,cost,within,pay⟩ :=
      timelyWindow (g:=g) (e:=e) tie y first eq lateCell room qt stock home kind h
    have within' : e.v ≤ T+10000000000000*halfRead j.s := by
      rify at within pos wide ⊢;linarith only [within,pos,wide]
    exact ⟨T,z,cost,⟨cost.trans_lt lateCell,within',pay.1,pay.2.1,pay.2.2.1,pay.2.2.2.trans color⟩,within⟩
  by_cases dry : j.clearBand o S W
  · obtain ⟨T,z,cost,use,_⟩ :=
      fromClear (fun p hp v h u => dry p hp v (cw.trans_lt h) u)
    refine .inl ⟨d,paid d T z S use left
      (fun p hp v h u => dry p hp v h (u.trans (add_le_add_left cost _))) ?_⟩
    have margin := use.2.1
    rify at margin exp pos wide ⊢;linarith only [margin,exp,pos,wide]
  unfold Stage.clearBand at dry
  push Not at dry
  obtain ⟨p,reachAt,z,lo,hi,harm⟩ := dry
  have lower : e.a < z+3*j.s.high := left.trans_lt lo
  have debt : e.v+9000000000000000000000*halfRead j.s < z+3*j.s.high+j.s.next.high := by
    rw [exp]; exact add_lt_add_left lo _
  have coverAge : e.v ≤ z+j.s.next.high := by
    rify at debt pos wide ⊢;linarith only [debt,pos,wide]
  have rest (charge : ∃ T q, T ≤ W ∧ z+500*halfRead j.s ≤ T ∧
        armSignal j e d T q ∧
        (∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h o c) ∧
        ∀ X u, LastOwner (g:=g) j o X u T → u < z+2000018*j.s.high) :
      notYet j e b :=
    ⟨P,W,k,d,p,z,first,eq,old,lateCell,room,on,qt,stock,home,kind,color,reachAt,harm,lower,hi,debt,charge⟩
  have finish (T : Time) (q : ℤ) (tw : T ≤ W) (use : armSignal j e d T q)
      (price : z+500*halfRead j.s ≤ T) : (∃ d, settled j e d) ∨ notYet j e b := by
    have after := afterRefined (g:=g) (j:=j) (e:=e) (d:=d) (y:=q) (o:=o) init survey
      rfl use.1 use.2.2.1 use.2.2.2.2.1 reachAt harm lower coverAge price (reach d T q · use)
    rcases after with outcome|pending
    · exact .inl ⟨d,outcome⟩
    exact .inr (rest ⟨T,q,tw,price,use,pending⟩)
  rcases lt_or_ge W (z+5000000000000*halfRead j.s) with early|safeAt
  · obtain ⟨T,q,tw,use,choice⟩ := nearPrice (g:=g) (j:=j) (e:=e) (z:=z) (p₀:=p) (d:=d)
      tie y part safe inside first eq lateCell room qt stock home kind color early
      ⟨reachAt,lower,hi,harm⟩ left exp.symm
    rcases choice with cleared|later
    · refine .inl ⟨d,paid d T q S use left cleared ?_⟩
      have margin := use.2.1
      rify at margin exp pos wide ⊢;linarith only [margin,exp,pos,wide]
    exact finish T q tw use later
  have anchor : |o-e.x| ≤ (j.s.next.B:ℤ) := by
    unfold o Ten.shift
    cases d <;> simp
  have guard : j.protectedBand o e.a e.a W := by
    apply j.flank_watch e.wideAt anchor
    · rify at fee wide pos ⊢; linarith only [fee,wide,pos]
    rify at fee right lateCell wide pos ⊢;linarith only [fee,right,lateCell,wide,pos]
  have mark : j.strike o e.a W p z := ⟨reachAt,lower,hi,harm⟩
  have later : z+18*j.s.high ≤ W-4000000000000*halfRead j.s := by
    apply le_tsub_of_add_le_right
    rify at safeAt pos wide ⊢;linarith only [safeAt,pos,wide]
  have drier : j.clearBand o (W-4000000000000*halfRead j.s) W := by
    intro m hm u hu ub bad
    have step : j.strike o e.a W m u := ⟨hm,(left.trans cw).trans_lt hu,ub,bad⟩
    have close := (j.near_hit guard mark step).2.1
    have h := later.trans_lt hu
    rify at close h ⊢;linarith only [close,h]
  obtain ⟨T,q,tw,use,margin⟩ := fromClear drier
  refine finish T q tw use ?_
  rify at margin safeAt lateCell pos wide ⊢;linarith only [margin,safeAt,lateCell,pos,wide]
end
end Gacs.Paper.Frontier.Cradle.Glass
