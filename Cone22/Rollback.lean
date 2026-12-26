module

public import Cone22.Visible

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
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
namespace Route
variable (route : Route j e c X z x b)
include route

theorem remote (on : k < j.s.Q) (lo : c ≤ p) (done : p ≤ e.v) (fee : p+20*j.s.high ≤ z)
    (old : Stock j e.x (pitch j e.x k) p (768*j.s.Q)) :
    c+1000000000*halfRead j.s < p := by
  by_contra! bound
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have ready := le_of_add_le_add_right (low.trans eq.le)
  have quiet : Frontier.Quiet j.s j.L j.h (pitch j e.x k) l p := by
    intro y side q start last bad
    have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
      rw [(limits j.s).1,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
    have reach := in_reach (o:=e.x) (y:=y) j on (by omega)
    have pos := Damage.positive j.s
    have head : c < q+8*j.s.high := by
      rify at pos start eq ⊢;linarith only [pos,start,eq]
    have close := (route.cluster.close
      ⟨reach,head,last.trans (add_le_add_left done _),bad⟩).2.2
    rify at pos close last fee;linarith only [pos,close,last,fee]
  have limit : p ≤ c+(200:Time)*stride j.s := by
    unfold stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact bound
  have charge : 768*j.s.Q+200*stepCost j.s ≤ 201*stepCost j.s := by unfold stepCost;omega
  have prior := Glass.Barrier.rewind quiet ready eq.symm 200 old charge lo le_rfl
    (by simpa using limit)
  exact prior.old.former (route.last.stamp.1.2.2.2 k on).2

theorem rollback (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (on : k < j.s.Q) (cone : arrives j.s i k u e.v)
    (ru : r < u) (read : TerminalRead j e.x (pitch j e.x k) r u)
    (start : c+12*j.s.high ≤ p) (date : p+50*halfRead j.s = r) :
    Stock j e.x (pitch j e.x k) p (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  obtain ⟨d,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ p from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 12) zero_le).trans
      (le_add_self.trans start))
  rw [add_comm] at eq
  have ready : c+10*j.s.high ≤ d := by
    rify at start eq ⊢;linarith only [start,eq]
  have span : r ≤ d+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at pos size date eq ⊢;linarith only [pos,size,date,eq]
  obtain ⟨col,see⟩ := route.arrivalColumn mid safe on ready span (cone.earlier ru.le)
  have bud : r ≤ p+600*halfRead j.s := date.ge.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have old := read.stock
  have prev := Recent.rollbackStock j r col see eq.symm (le_self_add.trans date.le) bud read.base
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left (by decide) _)⟩
  exact ⟨prev.1,prev.2⟩

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
