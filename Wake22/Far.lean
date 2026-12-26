module

public import Wake22.Wing

@[expose] public section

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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

theorem farStockAt (owner : AfterGap (g:=g) j e.x x b)
    (atB : b ≤ t) (mem : belonging j.A e.x (pitch j e.x i) t)
    (warm : a+2*j.s.high=p)
    (date : p+50*halfRead j.s=b) (budget : t ≤ b+1300*halfRead j.s)
    (safe : ∀ Y, 25*|Y-pitch j e.x i| ≤ (j.s.next.B:ℤ) →
      Seventeen.Locus.Column j.A Y a t ∧ ∀ v ∈ Set.Icc a t, viewed j.A Y v) :
    ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have through : t ≤ p+1400*halfRead j.s := by
    rify at date budget size pos ⊢; linarith only [date,budget,size,pos]
  have span : t ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at warm through size pos ⊢;linarith only [warm,through,size,pos]
  have stop := atB
  have start : a ≤ t := le_self_add.trans (warm.le.trans (le_self_add.trans (date.le.trans stop)))
  have law := Sprout.funds j
  obtain ⟨k,old⟩ := Seventeen.Locus.rooted (j.protocol law) j.clearClock
    j.orders (fun y m => (safe y m).1) mem start span
  have near := k.inside span
  obtain ⟨col,see⟩ := safe k.old.x near
  have root := col.short k.dates.2
  have after (u : Time) (lo : a ≤ u) (m : belonging j.A e.x k.old.x u) : b ≤ u := by
    by_contra! bad
    apply owner.2 _ u bad _ m
    rw [mul_assoc]
    change b ≤ u+600*halfRead j.s
    rify at lo date size warm pos ⊢;linarith only [lo,date,size,warm,pos]
  have late := after _ k.dates.1 k.mem
  have past : a+j.s.high < p := by
    rify at warm pos ⊢;linarith only [warm,pos]
  have pb : p+j.s.high < b := by
    rify at date size pos ⊢;linarith only [date,size,pos]
  have chain := initial_segment root (j.table law) old k.mem past
    (le_self_add.trans (date.le.trans late))
  let Y := k.old.x
  let absent (s : j.L.S) := ¬(Twelve.origin Y (j.cell s).2.core.val.toHead = e.x ∧ (j.cell s).2.kind = .member)
  have ap : a ≤ p := (le_self_add.trans warm.le)
  have off : absent (j.h Y p) := fun h => pb.not_ge ((after p ap h).trans le_self_add)
  have held : p ≤ k.old.t := le_self_add.trans (date.le.trans late)
  obtain ⟨u,pu,uk,act,out,none⟩ := Seventeen.firstExit (P:=absent) j.ground.regular.right
    j.ground.regular.finite held off (fun h => h k.mem)
  have active : belonging j.A e.x Y u := Classical.byContradiction out
  have bu := after _ (ap.trans pu.le) active
  have upper : u ≤ t := uk.trans k.dates.2
  have seen := see u ⟨ap.trans pu.le,upper⟩ _ le_rfl (lt_add_of_pos_right _ pos)
  obtain ⟨m,ms,mate,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt pu) act
  have was : j.M.L.present (j.h Y m) := by
    have on : j.M.L.present (j.A.h Y (max p m)) := (j.ground.letters _
      (chain.2.2 _ ⟨le_max_left _ _, (max_lt pu mate.1).le.trans uk⟩)).1
    rwa [throughout j.ground.regular.right mate (le_max_right _ _) (max_lt pu mate.1)] at on
  obtain ⟨r,mr,lag,soon,eq,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite ms mate was seen.2
  have ru := (lt_add_of_pos_right r (quarter_pos j.s)).trans_le lag
  have pr : p < r := lt_of_add_lt_add_right ((pb.trans_le bu).trans soon)
  have prior := chain.2.2 r ⟨pr.le,ru.le.trans uk⟩
  have other : (atCell j.A ⟨Y,r⟩).kind ≠ .member := by
    intro isMem
    have stay : heldFrom j.A e.x r k.old :=
      ⟨ru.le.trans uk,k.mem,fun v h => chain.2.2 v ⟨pr.le.trans h.1,h.2⟩⟩
    have prev := stay.current root (j.table law) (past.trans pr) le_rfl
      (see _ k.dates) (see r ⟨ap.trans pr.le,ru.le.trans upper⟩) isMem
    exact none r pr.le ru prev.1
  have liveNow : (atCell j.A ⟨Y,u⟩).kind.live := by rw [active.2];trivial
  have motion := (j.table law).switch _ _ (Table.vertical call prior liveNow)
  have finish := motion.resolve_left (fun stay => other (stay.1.trans active.2))
  change liveFinish (atCell j.A ⟨Y,r⟩) (atCell j.A ⟨Y,u⟩) at finish
  obtain ⟨age,_,addr,_⟩ := finish_survives finish liveNow
  have base : Twelve.colony Y (atCell j.A ⟨Y,r⟩).toHead = e.x := by
    unfold Twelve.colony
    rw [←addr]
    exact active.1
  have endAt := ru.le.trans upper
  have heldOld := rollbackStock j r (col.short endAt)
    (fun v h => see v ⟨h.1,h.2.trans endAt⟩) warm pr.le (endAt.trans through) base
    ⟨prior,other,age.ge.trans le_self_add⟩
  obtain ⟨n,on,loc⟩ := Cradle.Splice.spot active
  refine ⟨n,on,?_⟩
  rw [← loc]
  exact ⟨heldOld.1,heldOld.2⟩

theorem outerEndpoint (j : MachineStage g) (o X : ℤ) :
    ∃ i < j.s.Q, (i = 0 ∨ i = j.s.Q-1) ∧ (j.s.next.B:ℤ) ≤ 4*|X-pitch j o i| := by
  have size := (stages j.s).1
  have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have dist : pitch j o (j.s.Q-1)-pitch j o 0 = (j.s.next.B:ℤ)-j.s.B := by
    unfold Splice.pitch Nineteen.place
    rw [(limits j.s).1,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  by_cases far : (j.s.next.B:ℤ) ≤ 4*|X-pitch j o 0|
  · exact ⟨0,by omega,.inl rfl,far⟩
  refine ⟨j.s.Q-1,by omega,.inr rfl,?_⟩
  have h := abs_sub_le (pitch j o (j.s.Q-1)) X (pitch j o 0)
  rw [dist,abs_sub_comm _ X] at h
  have bound := le_abs_self ((j.s.next.B:ℤ)-j.s.B)
  omega

theorem endpointSector (on : i < j.s.Q) (endAt : i = 0 ∨ i = j.s.Q-1) :
    ∃ D, sector j.s o (pitch j o i) D := by
  have size := stockWidth j
  have inside : innerAddr j.s (i:ℤ) := by unfold innerAddr;omega
  rcases endAt with left|right
  · exact ⟨true,i,rfl,inside,by simp only [ite_true];unfold Twelve.center;omega⟩
  exact ⟨false,i,rfl,inside,by simp only [Bool.false_eq_true,ite_false];unfold Twelve.center;omega⟩

namespace Route
variable (route : Route j e c X z x b)
include route

theorem wingStock (pad : c+2*j.s.high ≤ p) (date : p+50*halfRead j.s=b)
    (close : 16*z ≤ 16*b+halfRead j.s) (room : b+1300*halfRead j.s ≤ e.v) :
    ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q) := by
  obtain ⟨d,eq⟩ := exists_add_of_le (le_add_self.trans pad)
  rw [add_comm] at eq
  have cd := le_of_add_le_add_right (pad.trans eq.le)
  have floor := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 4) zero_le).trans (route.earlyFloor.le.trans cd)
  obtain ⟨i,on,other,far⟩ := outerEndpoint j e.x X
  obtain ⟨D,side⟩ := endpointSector (o:=e.x) on other
  have budget : b+1202*halfRead j.s+4000000000*j.s.high ≤ b+1300*halfRead j.s := by
    have wide := Blank.room j
    rify at wide ⊢;linarith only [wide,NNReal.coe_nonneg j.s.high]
  obtain ⟨u,lo,hi,owner⟩ := WingReceipt.seen route close i on side le_rfl (budget.trans room)
  have last := (hi.trans budget).trans room
  refine farStockAt route.owner.1 (le_self_add.trans lo.le) owner eq.symm date
    (hi.trans budget) ?_
  intro Y near
  have safe : Frontier.Quiet j.s j.L j.h Y d u := by
    intro y close q start done bad
    have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
      rw [(limits j.s).1,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
    have tri := abs_sub_le y Y (pitch j e.x i)
    have reach := in_reach (o:=e.x) (y:=y) j on (by omega)
    have head : c < q+8*j.s.high := cd.trans_lt (start.trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    have hit := (route.cluster.close ⟨reach,head,done.trans (add_le_add_left last _),bad⟩).1
    have chain := abs_sub_le X y (pitch j e.x i)
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    unfold Restore.near at hit
    have short : |X-y| ≤ 12*(j.s.B:ℤ) := by rw [abs_le];omega
    omega
  exact ⟨j.quiet_column safe floor,fun _ h => j.quiet_see safe floor h.1 h.2⟩

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
