module

public import Cont.Younger
public import Basin23.AgePaid
public import Estuary23.Signal

@[expose] public section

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

theorem deepVast (s : Level) (r : Lift21.wideEnough ≤ s.plan.R) :
    s.process+1000000000000000000000000*s.Q ≤ s.U := by
  have pos : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  have pay := Nat.mul_le_mul_right s.Q
    (((by decide : 1000000000000000000000000 ≤ Lift21.wideEnough).trans r).trans (Nat.le_mul_of_pos_right _ pos))
  exact (Nat.add_le_add_left pay s.process).trans (le_self_add.trans le_self_add)

theorem deepMarginBound {s : Level} {r v : Time} {k : ℕ}
    (room : Lift21.wideEnough ≤ s.plan.R)
    (old : s.next.high ≤ v) (near : v ≤ w+10000000*halfRead s)
    (when₀ : r+267*s.high=w) (age₀ : s.U-1 ≤ k+(15000000*s.Q+801)) :
    ∃ l, priorPhase s l r k ∧
      l+2*halfRead s+((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4)+900000000000000000000*halfRead s ≤ w ∧
      l+1200000000000000000000*halfRead s ≤ w := by
  let n := (s.process+1000000000000000*s.Q)+10000000000000000000000*s.Q
  have cap := deepVast s room
  have q := (stages s).1
  have bound : n+1 ≤ k := by unfold n;omega
  have positive := (limits s).2.2.1
  have h := (limits s).2.2.2.1
  have lim := (limits s).2.2.2.2
  have tick : s.high ≤ halfRead s :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ s.Q by omega))
  have span : 20000000000000000000000*halfRead s ≤ (s.U:Time)*s.high := by
    unfold halfRead;rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20000000000000000000000*s.Q ≤ s.U by omega)) zero_le
  have fit : (n:Time) * (s.low/4) ≤ r := by
    have upper := (clock_floor s).trans old
    have small : (n:Time)*(s.low/4) ≤ (s.U:Time)*s.high := by
      exact mul_le_mul (by exact_mod_cast (show n ≤ s.U by unfold n;omega))
        ((div_le_self zero_le (by norm_num)).trans h) zero_le zero_le
    rify at upper near when₀ small span tick positive h ⊢
    linarith only [upper,near,when₀,small,span,tick,positive,h]
  obtain ⟨l,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  refine ⟨l,?_,?_⟩
  · unfold priorPhase
    rw [eq,add_assoc,←one_mul (s.low/4)] -- use n+1 paid calls
    convert add_le_add_right (mul_le_mul_of_nonneg_right
      (show ((n+1:ℕ):Time) ≤ (k:Time) by exact_mod_cast bound)
      (show 0 ≤ s.low/4 from zero_le)) l using 1
    all_goals push_cast;ring
  have price : l+((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4)+1300000000000000000000*halfRead s ≤ w := by
    have mul := mul_le_mul_of_nonneg_left lim (show (0:Time) ≤ s.Q from zero_le)
    unfold n at eq
    push_cast at eq
    unfold halfRead
    have pr : (0:Time) ≤ s.Q*s.high := zero_le
    rify at eq mul when₀ positive h pr ⊢
    linarith only [eq,mul,when₀,positive,h,pr]
  constructor
  · rify at price ⊢;linarith only [price,NNReal.coe_nonneg (halfRead s)]
  have gap : 0 ≤ ((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4) := zero_le
  rify at price gap ⊢;linarith only [price,gap,NNReal.coe_nonneg (halfRead s)]


theorem deepPrice (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (installed : Harbor.installed j init) (survey : Survey j e)
    (tie : Tie j) (x : ℤ) {z S : Time} {p₀ : ℤ}
    (site : i=j.s.Q/4 ∨ i=3*(j.s.Q/4))
    (safe : ∀ h, Tide.pocketAt j.s e.x i h → Quiet j.s j.L j.h h (e.a+10*j.s.high) e.v)
    (inside : 25*|x-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ))
    (ready : 10*j.s.high ≤ a) (date : w = a+4200*halfRead j.s)
    (last : w < e.v) (early : e.v ≤ a+reachSpan j.s)
    (qt : Quiet j.s j.L j.h x a e.v)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (home : Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = e.x)
    (growth : (atCell j.A ⟨x,w⟩).kind = .growth d)
    (color₀ : (atCell j.A ⟨x,w⟩).color = e.read.2.1.core.val.color)
    (close : w < z+500000000000000000000*halfRead j.s)
    (strike : j.strike (Ten.shift e.x (!d) j.s.next.B) e.a w p₀ z)
    (bound : e.a ≤ S) (spend : S+j.s.next.high = e.v+9000000000000000000000*halfRead j.s) :
    settled j e d ∨
    ∃ T y, T ≤ w ∧ z+500*halfRead j.s ≤ T ∧
      belonging j.A (Ten.shift e.x (!d) j.s.next.B) y T ∧
      j.s.process+1000000000000000*j.s.Q < (j.data y T).core.val.age.val ∧
      (j.data y T).core.val.age.val ≤ Gap15.stopAt j.s := by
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
  obtain ⟨l,paid,after,lead⟩ := deepMarginBound (s:=j.s) (k:=j.s.U-1-(15000000*j.s.Q+801)) room (le_add_self.trans early₀.le) short eq.symm (by omega)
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
  have H₀ := Tide.large_half j
  have hi : z ≤ w+3*j.s.high := strike.2.2.1
  have long₀ : e.a+10*j.s.high+2*j.s.high+400*j.s.high ≤ z := by
    rify at H₀ p bill short close early₀ ⊢; linarith only [H₀,p,bill,short,close,early₀]
  obtain ⟨A,anchor⟩ := exists_add_of_le (le_add_self.trans long₀ : 400*j.s.high ≤ z)
  rw [add_comm] at anchor
  have far := le_of_add_le_add_right (long₀.trans_eq anchor)
  have start : A ≤ r := by rify at p hi anchor eq ⊢;linarith only [p,hi,anchor,eq]
  have low := (limits j.s).2.2.2.1
  have rb : r+j.s.low ≤ e.v := by
    rify at low eq last p ⊢;linarith only [low,eq,last,p]
  have time : z+2000*halfRead j.s ≤ A+((j.s.Q/100:ℕ):Time)*(1000000*j.s.low) := by
    have cost := Tide.stripPaid j
    rify at anchor cost ⊢;linarith only [anchor,cost]
  have warm₀ : 2*j.s.high ≤ e.a+10*j.s.high := by
    have n : 0 ≤ e.a := zero_le
    rify at p n ⊢;linarith only [p,n]
  have near : |o-e.x| ≤ (j.s.next.B:ℤ) := by cases d <;> simp [o,Ten.shift]
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand o e.a e.a w := by
    apply j.flank_watch e.wideAt near
    · rify at bill H₀ p ⊢;linarith only [bill,H₀,p]
    rify at bill right last H₀ p ⊢;linarith only [bill,right,last,H₀,p]
  have rw₀ : r ≤ w := le_self_add.trans eq.ge
  have centered : A ≤ w := start.trans rw₀
  have clearTo : ∀ t, t ≤ A+j.s.high → t ≤ w → j.clearBand o S t := by
    intro t edge tw m hm u hu ub bad
    have mark : j.strike o e.a w m u := ⟨hm,bound.trans_lt hu,
      ub.trans (add_le_add_left tw _),bad⟩
    have bound₀ := (j.near_hit guard strike mark).2.2
    rify at bound₀ edge ub anchor p ⊢;linarith only [bound₀,edge,ub,anchor,p]
  have cleanS : S+801*halfRead j.s ≤ A := by
    rify at spend bill short close anchor H₀ p ⊢;linarith only [spend,bill,short,close,anchor,H₀,p]
  have sign : rawAt j o x l r d e.read.2.1.core.val.color := by
    refine ⟨now,?_,k,color.trans color₀⟩
    unfold age;rw [zero_mul,add_zero]
    exact SteadyBirth.phase_old paid le_rfl old₀
  have fork := openFork (M:=801*halfRead j.s) tie (Ridge.Sprout.funds j) warm₀ far
    (fun h near => by
      have geo := Tide.stripPocket site inside safe near
      exact ⟨geo.1, fun t _ _ old => Tide.noMemberInside _ geo.2 old⟩)
    start rb time sign (fun y t at₁ edge tr sig wild => SteadyBirth.eased (Ridge.Sprout.funds j)
      (clearTo t edge (tr.trans rw₀)) sig.1 ⟨sig.2.2.2,.inl sig.2.2.1⟩ (SteadyBirth.phase_old paid tr le_rfl) low₀
      (by
        have : ¬(headAt j.r j.h ⟨y,t⟩).age.val < j.s.U-2 := fun z => wild (.inl z)
        omega) (cleanS.trans at₁) le_rfl)
  rcases fork with ⟨y,t,at₀,edge,tr,h,tag₀⟩ | ⟨t,post,tr,h,young⟩
  · have tw := tr.trans rw₀
    have clear := clearTo t edge tw
    obtain ⟨a₀,aEq⟩ := exists_add_of_le
      (le_add_self.trans lead : 1200000000000000000000*halfRead j.s ≤ w)
    rw [add_comm] at aEq
    obtain ⟨u,uEq⟩ := exists_add_of_le (le_add_self.trans after :
      900000000000000000000*halfRead j.s ≤ w)
    rw [add_comm] at uEq
    have sa : S ≤ a₀ := by
      rify at aEq spend bill short H₀ p ⊢; linarith only [aEq,spend,bill,short,H₀,p]
    have strip : j.clearBand o a₀ t := fun m hm v hv hb => clear m hm v (sa.trans_lt hv) hb
    have between : a₀+4*j.s.high ≤ u := by
      rify at aEq uEq H₀ p ⊢;linarith only [aEq,uEq,H₀,p]
    have enough : WingLine.due j (u+534*halfRead j.s) < t := by
      unfold WingLine.due EarlyStrip.margin
      rw [show (splitSpan j.s:Time)*j.s.high = 2000000000000*halfRead j.s by
        unfold splitSpan halfRead;push_cast;ring]
      rify at close uEq anchor at₀ H₀ p ⊢;linarith only [close,uEq,anchor,at₀,H₀,p]
    have cheaper : l+2*halfRead j.s+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4)+900000000000000000000*halfRead j.s ≤ w := by
      refine le_trans ?_ after
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _) _
    obtain ⟨T,⟨lo,up⟩,Y,m⟩ := toMargin tie (Ridge.Sprout.funds j) strip
      (le_of_add_le_add_right (lead.trans aEq.le)) enough le_rfl
      (D:=d) (dye:=e.read.2.1.core.val.color)
      (x:=y) tag₀ h between (le_of_add_le_add_right (cheaper.trans uEq.le))
    left
    obtain ⟨mem,late,grows,hue⟩ := m
    have before := (up.trans tw).trans_lt last
    have soon : e.v ≤ T+10000000000000000000000*halfRead j.s := by
      rify at uEq lo short H₀ p ⊢;linarith only [uEq,lo,short,H₀,p]
    have cash : S+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s := by
      rify at uEq lo short H₀ p spend ⊢;linarith only [uEq,lo,short,H₀,p,spend]
    refine Harbor.payWindow (g:=g) (j:=j) (d:=d) init clock installed survey rfl before
      soon mem late grows hue bound
      (fun m h v l b => clear m h v l (b.trans (add_le_add_left up _))) cash
      (Harbor.authorize e) ?_
    intro c hc fee area past now
    exact Wings.reachBirth (g:=g) (j:=j) init e (!d) rfl hc fee area T past now mem
      (lt_of_le_of_lt le_self_add late) (by simpa only [Bool.not_not] using grows)
      soon before hue
  have left : e.a ≤ z+18*j.s.high := by
    have a₁ : e.a < z+3*j.s.high := strike.2.1
    rify at p a₁ ⊢;linarith only [p,a₁]
  have clear : j.clearBand o (z+18*j.s.high) w := by
    intro m hm u hu ub bad
    have mark : j.strike o e.a w m u := ⟨hm,left.trans_lt hu,ub,bad⟩
    have bound₀ := (j.near_hit guard strike mark).2.1
    rify at bound₀ hu ⊢;linarith only [bound₀,hu]
  have ls : l ≤ z+18*j.s.high := by
    rify at lead close H₀ p ⊢;linarith only [lead,close,H₀,p]
  have long : z+500*halfRead j.s+954*halfRead j.s ≤ t := by
    rify at post H₀ p ⊢;linarith only [post,H₀,p]
  have first : z+18*j.s.high+4*j.s.high ≤ z+500*halfRead j.s := by
    rify at H₀ p ⊢;linarith only [H₀,p]
  have pay : l+2*halfRead j.s+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤
      z+500*halfRead j.s := by
    rify at after close H₀ p ⊢;linarith only [after,close,H₀,p]
  obtain ⟨T,⟨lo,up⟩,Y,m⟩ := toEarlyBound tie (Ridge.Sprout.funds j) clear ls long
    (tr.trans rw₀) (D:=d) (dye:=e.read.2.1.core.val.color)
    (x:=x) ⟨h.2.2,.inl h.2.1⟩ h.1 first pay young
  exact .inr ⟨T,Y,up,lo,m.1,m.2.1,m.2.2.1⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
