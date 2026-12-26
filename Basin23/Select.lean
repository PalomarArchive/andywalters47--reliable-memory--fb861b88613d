module

public import Cont.Younger
public import Basin23.Pin
public import Basin23.AgePaid
public import Soundings23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.PaidWing
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open WingLine
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {n k : ℕ} {D dye : Bool}

def HomeMarginLoud (j : Stage p e) (o : ℤ) (u b : Time) (D dye : Bool) :=
  ∃ t ∈ Set.Icc u b, ∃ y, Gap15.belonging j.A o y t ∧
    (j.s.process+1000000000000000*j.s.Q) < (j.data y t).core.val.age.val ∧
    (j.data y t).core.val.growing D = true ∧ (j.data y t).core.val.color = dye

theorem landedMarginLoud (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (member : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (paid : j.priorCell o l ⟨x,v⟩) (window : v ∈ Set.Icc u b)
    (price : l+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    HomeMarginLoud j o u b D dye := by
  refine ⟨v,window,x,⟨?_,member⟩,?_,?_,tag.1⟩
  · change x-(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B = o
    exact sub_eq_iff_eq_add.mpr paid.1.2.2
  · by_contra! bad
    have q : age j.r j.h ⟨x,v⟩ 0 ≤ (j.s.process+1000000000000000*j.s.Q) := by unfold age; rw [zero_mul,add_zero];exact bad
    have lag := paid.2.2
    have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
    exact (lt_add_of_pos_right v pos).not_ge (lag.trans
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) zero_le) _).trans
       (price.trans window.1)))
  · exact (tag.2.resolve_left (fun g => by simp [member] at g)).2

theorem descendMarginLoud (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (early : a+4*j.s.high ≤ u)
    (paid : j.priorCell o l ⟨x,v⟩) (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (span : radius j.r j.h ⟨x,v⟩ < k)
    (cap : (headAt j.r j.h ⟨x,v⟩).age.val+k ≤ Gap15.stopAt j.s)
    (price : l+(k:Time)*j.s.high+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u)
    (room : u+(k:Time)*(267*j.s.high) ≤ v) (hi : v ≤ b) :
    HomeMarginLoud j o u b D dye := by
  induction k generalizing x v l with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_right_comm l] at price
    have start : l+j.s.high ≤ u := le_self_add.trans (le_self_add.trans price)
    by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact landedMarginLoud tag m paid ⟨le_self_add.trans (le_self_add.trans room),hi⟩
        ((add_le_add_left (le_self_add.trans le_self_add) _).trans price)
    obtain ⟨t,⟨lo,up⟩,y,h,rad,ageT,mark⟩ := step tie f dry (early.trans le_self_add)
      ⟨⟨paid.1,m,le_rfl⟩,paid,tag⟩ (by omega) hi (start.trans le_self_add) room
    exact ih h mark (by omega) (by omega) price lo (up.trans hi)

theorem toMarginLoud (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (start : l ≤ a) (long : WingLine.due j (u+534*halfRead j.s) < v) (hi : v ≤ b)
    (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (paid : j.priorCell o l ⟨x,v⟩) (early : a+4*j.s.high ≤ u)
    (price : l+2*halfRead j.s+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    HomeMarginLoud j o u b D dye := by
  have au : a ≤ u+534*halfRead j.s := (le_self_add.trans early).trans le_self_add
  obtain ⟨z,t,lo,up,h,mark,m⟩ := forced tie
    (show j.clearBand o (u+534*halfRead j.s) b from
      fun y h v l r => dry y h v (au.trans_lt l) r) (start.trans au) long hi tag paid
  rcases m with mem|cap
  · exact landedMarginLoud mark mem h ⟨le_self_add.trans lo,up⟩
      ((add_le_add_left le_self_add _).trans price)
  refine descendMarginLoud tie f dry early h mark (j.inside_radius h.1) cap ?_ ?_ up
  · convert price using 1; unfold halfRead; push_cast;ring
  · convert lo using 1; unfold halfRead; push_cast;ring

end
end Gacs.Paper.Frontier.Stage.PaidWing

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

private theorem distantFork (tie : Tie j) (x : ℤ)
    (ready : 10*j.s.high ≤ a) (date : w = a+4200*halfRead j.s)
    (last : w < e.v) (early : e.v ≤ a+reachSpan j.s)
    (qt : Quiet j.s j.L j.h x a e.v)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (home : Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = e.x)
    (growth : (atCell j.A ⟨x,w⟩).kind = .growth d)
    (dry : j.clearBand (Ten.shift e.x (!d) j.s.next.B) (w-4000000000000*halfRead j.s) w) :
    let o := Ten.shift e.x (!d) j.s.next.B
    ∃ T y, T ≤ w ∧ e.v ≤ T+4000000000000*halfRead j.s ∧
      belonging j.A o y T ∧ j.s.process+1000000000000000*j.s.Q < (j.data y T).core.val.age.val ∧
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
  obtain ⟨l,paid,after,lead⟩ := wideMarginBound (s:=j.s) (k:=j.s.U-1-(15000000*j.s.Q+801)) room (le_add_self.trans early₀.le) short eq.symm (by omega)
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
  obtain ⟨a₀,A⟩ := exists_add_of_le (show 4000000000000*halfRead j.s ≤ w from (mul_le_mul_of_nonneg_right (by norm_num : (_:Time) ≤ 12000000000000) zero_le).trans (le_add_self.trans lead))
  rw [add_comm] at A
  obtain ⟨u,U⟩ := exists_add_of_le (show 3000000000000*halfRead j.s ≤ w from (mul_le_mul_of_nonneg_right (by norm_num : (_:Time) ≤ 12000000000000) zero_le).trans (le_add_self.trans lead))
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
  obtain ⟨T,⟨lo,up⟩,y,h⟩ := toMarginLoud tie (Ridge.Sprout.funds j) dry'
    (by rify at lead A H p ⊢;linarith only [lead,A,H,p]) long (tr₀.trans (le_self_add.trans eq.ge))
    (D:=d) (dye:=(atCell j.A ⟨x,w⟩).color) (x:=y₀) tag₀ pre ready₀ (by rify at after U H p ⊢;linarith only [after,U,H,p])
  refine ⟨T,y,up,?_,h⟩
  rify at U lo short H p ⊢;linarith only [U,lo,short,H,p]


open Harbor Stage.WindowCost Stage.Pending WorkBand

def Basin.Price (r : Soundings.Row j e) :=
  (r.z+1000000000000*halfRead j.s ≤ r.T ∧ Basin.Hot r) ∨
  (r.T ≤ r.z+5000000000000*halfRead j.s ∧ Basin.Hot r ∧
    (j.data r.y r.T).core.val.age.val ≤ stopAt j.s)

theorem farFork (tie : Tie j) (init : j.startBirth) (there : j.U.L.present e.read) (other : ¬RecentGerm j e)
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
    (∃ d, settled j e d) ∨ (∃ r : Soundings.Row j e, Basin.Quarter r ∧ Basin.Price r) := by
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
      ∃ T q, T ≤ W ∧ armSignal j e d T q ∧ e.v ≤ T+4000000000000*halfRead j.s ∧ j.s.process+1000000000000000*j.s.Q < (j.data q T).core.val.age.val := by
    obtain ⟨T,z,cost,within,pay⟩ :=
      distantFork (g:=g) (e:=e) tie y first eq lateCell room qt stock home kind h
    have within' : e.v ≤ T+10000000000000*halfRead j.s := by
      rify at within pos wide ⊢;linarith only [within,pos,wide]
    exact ⟨T,z,cost,⟨cost.trans_lt lateCell,within',pay.1,(lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 4 ≤ 1000000000000000)) _) pay.2.1),pay.2.2.1,pay.2.2.2.trans color⟩,within,pay.2.1⟩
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
        ((z+1000000000000*halfRead j.s ≤ T ∧ j.s.process+1000000000000000*j.s.Q < (j.data q T).core.val.age.val) ∨ (T ≤ z+5000000000000*halfRead j.s ∧ j.s.process+1000000000000000*j.s.Q < (j.data q T).core.val.age.val ∧ (j.data q T).core.val.age.val ≤ stopAt j.s)) ∧
        (∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h o c) ∧
        ∀ X u, LastOwner (g:=g) j o X u T → u < z+2000018*j.s.high) :
      (∃ r : Soundings.Row j e, Basin.Quarter r ∧ Basin.Price r) :=
    by
      obtain ⟨T,q,tw,age,sig,choice,lastCap,lastOwner⟩ := charge
      exact ⟨⟨x,b,owner,short,P,W,k,d,p,z,o,rfl,first,eq,old,lateCell,room,on,qt,
        ⟨stock,home,kind,color⟩,reachAt,harm,lower,hi,debt,T,q,tw,age,sig,lastCap,lastOwner⟩,
        ⟨i,part,safe,inside⟩,choice⟩
  have finish (T : Time) (q : ℤ) (tw : T ≤ W) (use : armSignal j e d T q)
      (price : z+500*halfRead j.s ≤ T)
      (choice : (z+1000000000000*halfRead j.s ≤ T ∧ j.s.process+1000000000000000*j.s.Q < (j.data q T).core.val.age.val) ∨ (T ≤ z+5000000000000*halfRead j.s ∧ j.s.process+1000000000000000*j.s.Q < (j.data q T).core.val.age.val ∧ (j.data q T).core.val.age.val ≤ stopAt j.s)) : (∃ d, settled j e d) ∨ (∃ r : Soundings.Row j e, Basin.Quarter r ∧ Basin.Price r) := by
    have after := afterRefined (g:=g) (j:=j) (e:=e) (d:=d) (y:=q) (o:=o) init survey
      rfl use.1 use.2.2.1 use.2.2.2.2.1 reachAt harm lower coverAge price (reach d T q · use)
    rcases after with outcome|pending
    · exact .inl ⟨d,outcome⟩
    exact .inr (rest ⟨T,q,tw,price,use,choice,pending⟩)
  rcases lt_or_ge W (z+5000000000000*halfRead j.s) with early|safeAt
  · obtain ⟨T,q,tw,use,choice⟩ := nearPriceBound (g:=g) (j:=j) (e:=e) (z:=z) (p₀:=p) (d:=d)
      tie y part safe inside first eq lateCell room qt stock home kind color early
      ⟨reachAt,lower,hi,harm⟩ left exp.symm
    rcases choice with cleared|later
    · refine .inl ⟨d,paid d T q S use left cleared ?_⟩
      have margin := use.2.1
      rify at margin exp pos wide ⊢;linarith only [margin,exp,pos,wide]
    exact finish T q tw use later.1 (.inr ⟨tw.trans early.le,later.2⟩)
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
  obtain ⟨T,q,tw,use,margin,hot⟩ := fromClear drier
  refine finish T q tw use ?_ (.inl ⟨?_,hot⟩)
  all_goals rify at margin safeAt lateCell pos wide ⊢;linarith only [margin,safeAt,lateCell,pos,wide]
theorem highSelect (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (installed : Harbor.installed j init) (other : ¬ RecentGerm j e)
    (short : ShortOwner j e) (survey : Survey j e) (print : sealedRead (g:=g) j e) :
    Newborn.originAt j e ∨ (∃ r : Soundings.Row j e, Basin.Quarter r ∧ Basin.Price r) := by
  obtain ⟨x,b,owner,bound⟩ := short
  rcases farFork (g:=g) (j:=j) (WingLine.tied j) init print.there other owner bound
      survey (actual_window init clock installed survey)
      (actual_reach init) with ⟨d,⟨z,bid⟩,here⟩|old
  · exact .inl (.inl ⟨(!d,z),bid,here⟩)
  exact .inr old


end
end Gacs.Paper.Frontier.Cradle.Glass
