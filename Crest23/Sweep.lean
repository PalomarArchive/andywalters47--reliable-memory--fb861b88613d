module

public import Crest23.Carry
public import Crest23.ColdCentre

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain

open Stage.FirstBlock

def ticks (s : Level) := 800000*s.Q

theorem price_at_margin (h : j.s.U ≤ (headAt j.r j.h ⟨x,a⟩).age.val+5003*j.s.Q) :
    room j (a+700000*halfRead j.s) x a ∅ := by
  have W := stockWidth j
  have cost : splitReserve j.s (age j.r j.h ⟨x,a⟩ 0) (radius j.r j.h ⟨x,a⟩) 0
      + 512 ≤ 700000*j.s.Q := by
    simp only [splitReserve,Twenty.age,zero_mul,add_zero]
    omega
  have cmp := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cost)
    (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,add_mul,mul_assoc] at cmp
  unfold FirstBlock.room dueAt
  simp only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,add_assoc]
  exact add_le_add_right cmp _

/-- Above the cutoff, the cold column must already have had a late
age at the margin. This is the initial discount, with the empty list.
Only actual linked blockers then draw time against the 5Q reserve. -/
theorem swept (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, Stage.edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age)
    (hi : t ≤ b) (late : clockDate j.s a (ticks j.s) < t)
    (soon : t ≤ clockDate j.s a (ticks j.s+8)) (on : i < j.s.Q) :
    (stateRow j.r j.h o t i).age.val < newRange j.s := by
  let m := EarlyStrip.margin j a
  let x := pitch j o i
  have am : a ≤ m := le_self_add
  have W := stockWidth j
  have H := Damage.positive j.s
  have early : m+700000*halfRead j.s+5120*halfRead j.s ≤ clockDate j.s a (ticks j.s) := by
    rw [show m = a+2820*j.s.high from rfl,clockDate,ticks,Nat.cast_mul,Nat.cast_ofNat]
    unfold halfRead
    have width : 1*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ j.s.Q by omega)) zero_le
    rify at width H ⊢;nlinarith only [width,H]
  have mt : m < t := le_self_add.trans_lt (le_self_add.trans_lt (early.trans_lt late))
  have at₀ := am.trans mt.le
  have cut : j.Intact o a t :=
    ⟨fun z r w l d => strip.dry z r w l (d.trans (add_le_add_left hi _)),
      fun n h v range => strip.safe n h v ⟨range.1,range.2.trans hi⟩,
      fun v range => strip.held v ⟨range.1,range.2.trans hi⟩⟩
  have run : MemberRun j.A x a m :=
    ⟨j.ground,am,fun v h => ((cut.held v ⟨h.1,h.2.trans mt.le⟩).2 i on).2,
      fun v h => cut.safe i on v ⟨h.1,h.2.trans mt.le⟩⟩
  have drift := j.edge_drift run (n:=2820) (by rw [Nat.cast_ofNat];exact le_rfl)
    (k:=5002*j.s.Q) (initial i on)
  have edge : Stage.edgeAge (5003*j.s.Q) (stateRow j.r j.h o m i).age := by
    change Stage.edgeAge _ (stateRow j.r j.h o m i).age at drift
    unfold Stage.edgeAge at drift ⊢
    omega
  have col := Recall.cold_line cut on ⟨am,mt.le⟩ (.inr (by
    unfold m EarlyStrip.margin
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) H) _)) edge
    (n:=ticks j.s+8) (soon.trans (add_le_add_left am _))
  by_contra! bad
  change newRange j.s ≤ (j.data x t).core.val.age.val at bad
  unfold newRange at bad
  have old := col.resolve_left (by
    change ¬(j.data x t).core.val.age.val ≤ _
    unfold ticks;omega)
  have ready : 6*(ticks j.s+8)+1 ≤ age j.r j.h ⟨x,t⟩ 0 - Gap15.stopAt j.s := by
    have top : j.s.U ≤ (j.data x t).core.val.age.val+5003*j.s.Q := old.1
    simp only [Twenty.age,zero_mul,add_zero]
    change _ ≤ (j.data x t).core.val.age.val - _
    unfold ticks Gap15.stopAt shrinkAges
    omega
  have row := cut.held t ⟨at₀,le_rfl⟩
  have now : j.priorCell o a ⟨x,t⟩ :=
    ⟨j.cohort_resident row on,Or.inr (row.2 i on).2,prior_timed soon (by omega)⟩
  have large : FirstBlock.high j a x t := prior_timed soon (by omega)
  have seen : Entry j o m (m+700000*halfRead j.s) x t :=
    ⟨m,∅,mt.le,.nil,price_at_margin (j:=j) old.2.1⟩
  exact late.not_ge ((price_bound cut (Damage.funds j) le_rfl now large seen).trans early)

end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
