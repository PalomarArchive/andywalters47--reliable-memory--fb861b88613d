module

public import Shoulder22.Earlier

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
theorem Route.collar (route : Route j e c X z x b) (fits : Fits (g:=g) j e scar) :
    Recent.Shield j e.x c e.v scar :=
  fits c route.recent

namespace Route
variable (route : Route j e c X z x b)
include route

theorem noMark (last : RecentStamp j e.x c e.v) (lo : c ≤ t) (done : t ≤ e.v) (short : t ≤ c+1000000000*halfRead j.s)
    (dye : Bool) : ¬Splice.Mark j e.x t dye (12000*j.s.Q) := by
  intro mark
  obtain ⟨i,on,far,_,_⟩ := shortBridge j e.x X 0 (by have := stockWidth j;omega)
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have ready := le_of_add_le_add_right (low.trans eq.le)
  have quiet := route.cluster.columns eq.symm le_rfl i on far
  obtain ⟨m,base,_⟩ := mark i on
  have old : Stock j e.x (pitch j e.x i) t (12000*j.s.Q) := ⟨base,m⟩
  have limit : t ≤ c+(200:Time)*stride j.s := by
    unfold stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact short
  have prior := Glass.Barrier.rewind quiet ready eq.symm 200 old (by unfold stepCost;omega)
    lo done (by simpa using limit)
  exact prior.old.former (last.stamp.1.2.2.2 i on).2

theorem preWindow (last : RecentStamp j e.x c e.v) (past : c+900000000*halfRead j.s ≤ p)
    (stop : p ≤ e.v) (fee : p+20*j.s.high ≤ z) :
    ReturnWindow j e.x (c+900000000*halfRead j.s) p := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [cost,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have broken : BrokenRow j e.x l (c+900000000*halfRead j.s) p := by
    refine ⟨(route.cluster.pre stop fee).dry eq.symm le_rfl,?_,
      route.noMark last le_self_add (past.trans stop) ?_⟩
    · rw [span]
      rify at size eq pos ⊢;linarith only [size,eq,pos]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact broken.window

theorem remote (last : RecentStamp j e.x c e.v) (on : k < j.s.Q) (lo : c ≤ p) (done : p ≤ e.v) (fee : p+20*j.s.high ≤ z)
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
  exact prior.old.former (last.stamp.1.2.2.2 k on).2

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
