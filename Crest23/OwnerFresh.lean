module

public import Centre22.Thrice
public import Centre22.Result
public import Spent21.Result
public import Reset21.Result
public import Native22.History
public import Loss21.Result
public import Passage22.Result

public import Return21.Result
public import Barrier21.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Centre
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Glass.Barrier
theorem fresh_later (init : j.startBirth)
    (unlinked : ¬∃ c, LastStamp j e.x c e.v ∧ linkedDates j.r j.h e.x c e.v)
    (src : FreshSource j e.x p x b e.v) (last : LastStamp j e.x c e.v)
    (bc : b ≤ c) : False := by
  have size : 0 < j.s.Q := by have := stockWidth j;omega
  have now := e.cap.1.2.2
  have terminal := Sprout.stamped now size
  rcases last.window (installed_window g j init e) with ⟨r₀,cr,loss⟩|⟨link,_,_⟩
  case inr => exact unlinked ⟨c,last,link⟩
  obtain ⟨r,gap⟩ := Glass.Barrier.first_gap last cr loss.toGapDates
  have br := bc.trans gap.after
  have no_stock {u : Time} (bound : r+900000000*halfRead j.s ≤ u) (uv : u ≤ e.v) :=
    fun y => src.noRelapse terminal y u (by
      rw [mul_assoc]
      exact (add_le_add br (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans bound) uv
  by_cases strike : EarlyStrike j e.x c r
  case neg =>
    obtain ⟨X,z,cluster⟩ := Damage.cluster_exists last
    obtain ⟨l,d,down⟩ := Glass.Barrier.collapse last gap (cluster.old_enough init last) strike
    obtain ⟨D,side⟩ := Glass.Barrier.corridor_far j e.x X
    obtain ⟨a,quiet⟩ := down.protected cluster side
    obtain ⟨i,on,t,early,tv,old⟩ := down.source quiet now
    exact no_stock ((Glass.Barrier.return_date last down).trans early.le) tv _ old.home old.old
  obtain ⟨X,z,loc,lo,hi,bad⟩ := strike
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have endAt := Damage.half_end gap.toGapDates
  have clk : z ≤ e.v+3*j.s.high := by
    rify at wide pos hi endAt ⊢;linarith only [wide,pos,hi,endAt]
  have cluster := Damage.cluster_of last (X:=X) (h:=z) ⟨loc,lo,clk,bad⟩
  let d := r+8000000000*j.s.high
  let w := d+60000000*j.s.high
  let next := w+4000000000000*j.s.high
  let final := w+8000000000000*j.s.high

  have floor : 4*j.s.high ≤ r :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (src.ready.trans (le_self_add.trans (src.paid.trans br)))
  obtain ⟨l,date⟩ := exists_add_of_le (show 2*j.s.high ≤ r from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rw [add_comm] at date
  have ready : 2*j.s.high ≤ l := by
    rify at floor date ⊢;linarith only [floor,date]
  have dry : j.clearBand e.x d e.v := by
    have hw : z+40*j.s.high ≤ d := by unfold d;rify at pos hi ⊢;linarith only [pos,hi]
    exact fun y on p a b => cluster.dry y on p (hw.trans_lt a) b

  have stock : Spent (g:=g) j e.x (traceStart j.s d) e.v := by
    intro t date' y base old
    rcases le_or_gt t (traceEnd j.s d) with ht|ht
    · exact Damage.long_no_stock (checked_from dry) (cluster.columns date.symm gap.after)
        ready date.symm le_self_add le_rfl (Hinge.hinge last gap).2.2
        date'.1 date'.2 ht ⟨base,old⟩
    exact no_stock ((add_le_add (show r ≤ d from le_self_add)
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans ht.le) date'.2 y base old
  have late : Paid j e.x c r d e.v := ⟨gap,le_self_add,dry,stock,now⟩
  have room : final+terminalSpan j.s ≤ r+halfRead j.s := by
    unfold final w d terminalSpan
    rify at wide pos ⊢;linarith only [wide,pos]
  have nf : next ≤ final := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨x₁,s₁,t₁,h₁,e₁⟩ := late.exit (t:=w) le_rfl ((add_le_add_left
    (show w ≤ final from le_self_add) _).trans room)
  obtain ⟨x₂,s₂,t₂,h₂,e₂⟩ := late.exit (t:=next) le_self_add ((add_le_add_left nf _).trans room)
  obtain ⟨x₃,s₃,t₃,h₃,e₃⟩ := late.exit (t:=final) le_self_add room
  have lo₂ := h₂.1
  have lo₃ := h₃.1
  have hi₁ := h₁.2
  have hi₂ := h₂.2
  have hi₃ := h₃.2
  have out₁ := e₁.after
  have out₂ := e₂.after
  have ut := h₁.1.trans e₁.before.le
  have warm : d+10*j.s.high ≤ t₁ := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (10:Time) ≤ 60000000) zero_le) d).trans ut
  refine thrice init e₁ e₂ e₃ ?_ ?_ ?_ (Break.pitch_guard dry warm (hi₃.trans (room.trans endAt)))
  · unfold terminalSpan at hi₁
    unfold next at lo₂
    rify at hi₁ out₁ lo₂ pos ⊢;linarith only [hi₁,out₁,lo₂,pos]
  · unfold terminalSpan at hi₂
    unfold next at hi₂
    unfold final at lo₃
    rify at hi₂ out₂ lo₃ pos ⊢;linarith only [hi₂,out₂,lo₃,pos]
  unfold terminalSpan final at hi₃
  rify at hi₃ ut pos ⊢;linarith only [hi₃,ut,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Centre

