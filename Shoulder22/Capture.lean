module

public import Shoulder22.Settling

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
open Spine.Passage.Chain
namespace Route
variable (route : Route j e c X z x b)
include route

theorem reserve (h : Time) (after : z+6600000000*j.s.high ≤ h) (done : h ≤ e.v) :
    Nineteen.reserve j.s j.L j.h e.x h := by
  rintro y lo hi ⟨u,near,bad⟩
  have pos := Damage.positive j.s
  have margin : z+40*j.s.high+56000001*j.s.high ≤ z+6600000000*j.s.high := by
    rify at pos ⊢;linarith only [pos]
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt lo)
  refine route.cluster.dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

theorem candidateAt (F : Frame j e.x b z e.v s q n)
    (first : q+1+6600000000*j.s.high ≤ v)
    (limit : v+900000000001*j.s.high ≤ q+1+3000000000000*j.s.high)
    (band : Settling (g:=g) j e.x v) :
    ∃ k, b ≤ k ∧ k ≤ b+1210*halfRead j.s ∧
      candidate j.r j.h e.x k ∧ patient j.r j.h e.x k := by
  have stop := limit.trans F.window.horizon
  have ready : max b z ≤ q+1 := le_self_add.trans (F.stock.after.trans le_self_add)
  have low : z+6600000000*j.s.high ≤ v :=
    (add_le_add_left ((le_max_right _ _).trans ready) _).trans first
  have past : q+1 ≤ v := le_self_add.trans first
  have start : b ≤ v := (le_max_left _ _).trans (ready.trans past)
  have roof : v+900000000001*j.s.high ≤ q+1+3014000000000*j.s.high :=
    limit.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  obtain ⟨row,i,site,young⟩ := band
  have room : v ≤ endAt := le_self_add
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (route.reserve _ (low.trans le_self_add) stop) (row _ ⟨room,le_rfl⟩)
  have margin : v+settleSpan j.s ≤ y := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨y,start.trans (le_self_add.trans margin),early.trans (roof.trans F.limit),cand,?_⟩
  intro h hy bound
  have vh := le_of_add_le_add_right (margin.trans bound)
  have hEnd := hy.trans early
  refine ⟨row h ⟨vh,hEnd⟩,?_⟩
  let Y := pitch j e.x (j.s.Q/2)
  have lane := F.window.throughout middle past vh (hEnd.trans roof)
  have seen := lane.run le_rfl vh le_rfl
    (fun u range => ((row u ⟨range.1,range.2.trans hEnd⟩).2.2 _ middle).2)
  have drift := j.body_drift seen (n:=900000000001) (by simpa only [Nat.cast_ofNat] using hEnd) (by
    intro y when
    have last := when.2.trans hEnd
    exact F.window.young y ⟨past.trans when.1,last.trans roof⟩ _
      (Sprout.stamped (row y ⟨when.1,last⟩).cohort middle))
  change posAge j Y h ≤ posAge j Y v + 2*900000000001 + 2 at drift
  change posAge j Y v ≤ posAge j (pitch j e.x i) v + j.s.Q/2 at near
  change 4*posAge j Y h ≤ 3*j.s.Q
  omega

theorem long (last : LastStamp j e.x c e.v) (near : b ≤ z+2000000*j.s.high)
    (close : 16*z ≤ 16*b+halfRead j.s) (duration : b+1300*halfRead j.s < e.v)
    (no : ¬Terminal j e z b) : sealedRead (g:=g) j e := by
  intro scar fits
  by_cases any : ∃ i < j.s.Q, Stage.inside j.s i 1000000000000000 ∧
      j.cleanStrip e.x i 1000000000000000 c e.v
  case neg =>
    have shield := route.collar fits
    exfalso
    apply noEmpty (g:=g) (j:=j) (o:=e.x) (t:=e.v) (scar:=scar)
    intro d f away k
    exact (any ⟨_,Scalar.inside (Ribbon.receiver305 g).scale f k,shield.2 f away k⟩).elim
  obtain ⟨i,on,mid,safe⟩ := any
  obtain ⟨s,q,n,F⟩ := route.frame close duration no
  obtain ⟨v,first,stop,band⟩ := route.settling near close mid safe on F
  obtain ⟨k,bk,limit,cand,full⟩ := route.candidateAt F first stop band
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Sprout.funds j))
  have next : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have budget : k ≤ b+j.s.next.high := by
    apply limit.trans
    apply add_le_add_right
    refine le_trans ?_ next
    unfold reachSpan
    rw [mul_assoc 10000000]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  obtain ⟨u,bu,uk,cap⟩ := relativeCapture route.owner bk budget cand full
  have strict := limit.trans_lt ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans_lt duration)
  exact (last.final u (route.late.trans_le bu) (uk.trans_lt strict) cap).elim

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
