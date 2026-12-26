module

public import Shoulder22.Pin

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

theorem rollbackStock (j : MachineStage g) (r : Time)
    (col : Seventeen.Locus.Column j.A x u r) (views : ∀ v ∈ Set.Icc u r, viewed j.A x v)
    (pad : u+2*j.s.high = p) (pr : p ≤ r) (budget : r ≤ p+1400*halfRead j.s)
    (base : Twelve.colony x (atCell j.A ⟨x,r⟩).toHead = o)
    (state : Mature (atCell j.A ⟨x,r⟩) 72180) :
    Twelve.colony x (atCell j.A ⟨x,p⟩).toHead = o ∧
    Mature (atCell j.A ⟨x,p⟩) (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have wide := Glass.Barrier.huge j
  have span : r ≤ u+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at wide pos pad budget ⊢;linarith only [wide,pos,pad,budget]
  have past : u+j.s.high < p := by
    rify at pos pad ⊢;linarith only [pos,pad]
  have law := j.table (Sprout.funds j)
  have room : 72180 ≤ lossJ j.s := by
    have size := stockWidth j
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have stays := col.old_unbroken law j.orders span state room
  have idx := col.preserved law stays past pr le_rfl
    (show presentResidue j.A x r (index (atCell j.A ⟨x,r⟩).toHead) from ⟨state.live,rfl⟩)
  obtain ⟨h⟩ := col.lifetime (z':=⟨x,r⟩) pr
    (fun w k => col.old_live stays (past.trans_le k.1) k.2 law state.live)
    past le_rfl (views _ ⟨le_self_add.trans past.le,pr⟩) span
  have prev := h.older_role law state
  have count := priceSpan h 1400 (by rw [Nat.cast_ofNat,mul_assoc];exact budget)
  have cost := (Cradle.Splice.meter j (Sprout.funds j) h state.former).2.1
  refine ⟨?_,prev.live,prev.former,?_⟩
  · unfold Twelve.colony
    rw [idx.2]
    exact base
  change 132*(atCell j.A ⟨x,r⟩).age.val ≤
    132*(atCell j.A ⟨x,p⟩).age.val + h.n + 132 at cost
  have age : j.s.U-1 ≤ (atCell j.A ⟨x,r⟩).age.val+72180 := state.age
  change j.s.U-1 ≤ (atCell j.A ⟨x,p⟩).age.val + 768*j.s.Q
  change 2*h.n ≤ 3*(1400+1)*j.s.Q at count
  have := stockWidth j
  omega



theorem farStock (owner : LastOwner (g:=g) j e.x x b e.v)
    (site : i < j.s.Q)
    (warm : a+2*j.s.high=p)
    (date : p+50*halfRead j.s=b) (budget : e.v ≤ b+1300*halfRead j.s)
    (safe : ∀ Y, 25*|Y-pitch j e.x i| ≤ (j.s.next.B:ℤ) →
      Seventeen.Locus.Column j.A Y a e.v ∧ ∀ v ∈ Set.Icc a e.v, viewed j.A Y v) :
    ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have through : e.v ≤ p+1400*halfRead j.s := by
    rify at date budget size pos ⊢; linarith only [date,budget,size,pos]
  have span : e.v ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at warm through size pos ⊢;linarith only [warm,through,size,pos]
  have stop := owner.2.1
  have start : a ≤ e.v := le_self_add.trans (warm.le.trans (le_self_add.trans (date.le.trans stop)))
  have here := e.cap.1.2.2
  have mem := Sprout.stamped here site
  have law := Sprout.funds j
  obtain ⟨k,old⟩ := Seventeen.Locus.rooted (j.protocol law) j.clearClock
    j.orders (fun y m => (safe y m).1) mem start span
  have near := k.inside span
  obtain ⟨col,see⟩ := safe k.old.x near
  have root := col.short k.dates.2
  have after (u : Time) (lo : a ≤ u) (m : belonging j.A e.x k.old.x u) : b ≤ u := by
    by_contra! bad
    apply owner.1.2 _ u bad _ m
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
  have upper : u ≤ e.v := uk.trans k.dates.2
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

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
