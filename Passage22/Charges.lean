module

public import Passage22.Label

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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

def witness (j : MachineStage g) (o : ℤ) (s : Time) (l : Fin (2*j.s.Q)) : Time :=
  if h : ∃ u, Recorded j o s l u then h.choose else 0

theorem witness_spec {l : Fin (2*j.s.Q)} (r : Recorded j o s l u) :
    Recorded j o s l (witness j o s l) := by
  have h : ∃ u, Recorded j o s l u := ⟨u,r⟩
  unfold witness
  rw [dite_eq_left h]
  exact h.choose_spec

def fee (j : MachineStage g) (r v : Time) :=
  10000 * min (5000000000000*j.s.high) (v+3*j.s.high-r)

def rent (j : MachineStage g) (o : ℤ) (s v : Time) :=
  ∑ l : Fin (2*j.s.Q), fee j (witness j o s l) v

theorem fee_mono (j : MachineStage g) (r : Time) : Monotone (fee j r) := by
  intro u v le
  unfold fee
  exact mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (tsub_le_tsub_right (add_le_add_left le _) _)) zero_le

theorem rent_mono (j : MachineStage g) (o : ℤ) (s : Time) : Monotone (rent j o s) := by
  intro u v le
  exact Finset.sum_le_sum fun _ _ => fee_mono j _ le

theorem rent_bound (j : MachineStage g) (o : ℤ) (s v : Time) :
    rent j o s v ≤ 1000000000000000000*halfRead j.s := by
  have point (l : Fin (2*j.s.Q)) :
      fee j (witness j o s l) v ≤ 10000*(5000000000000*j.s.high) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun l _ => point l)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold halfRead
  push_cast
  calc
    _ = 100000000000000000*((j.s.Q:Time)*j.s.high) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le

theorem fee_jump (j : MachineStage g)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (during : r ≤ v) (close : v ≤ r+4000000000000*j.s.high)
    (lo : p < r+j.s.high) (hi : r < p+j.s.high) :
    fee j p u+1000*j.s.high ≤ fee j p v := by
  have pos := Damage.positive j.s
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have before : p ≤ u+3*j.s.high := by
    rify at pos during near lo ⊢
    linarith only [pos,during,near,lo]
  have after : p ≤ v+3*j.s.high := before.trans
    (add_le_add_left (le_self_add.trans lag) _)
  have bound : v+3*j.s.high-p ≤ 5000000000000*j.s.high := by
    apply tsub_le_iff_right.mpr
    rify at pos close hi ⊢
    linarith only [pos,close,hi]
  have prev := (tsub_le_tsub_right (add_le_add_left (le_self_add.trans lag) (3*j.s.high)) p).trans bound
  unfold fee
  rw [min_eq_right prev,min_eq_right bound]
  have x := tsub_add_cancel_of_le before
  have y := tsub_add_cancel_of_le after
  rify at x y lag ratio pos ⊢
  linarith only [x,y,lag,ratio,pos]

theorem Coast.jump (f : Coast j o d w t s)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (record : r ∈ Set.Icc s (s+2*length j.s))
    (during : r ≤ v) (close : v ≤ r+4000000000000*j.s.high)
    (loss : Debit.Loss j o i r p) :
    rent j o s u+1000*j.s.high ≤ rent j o s v := by
  let l : Fin (2*j.s.Q) := ⟨code j i s r,code_lt j loss.site record⟩
  have here : Recorded j o s l r := ⟨record,i,p,loss,rfl⟩
  have other := witness_spec here
  have jump := fee_jump j lag near during close (f.near here other) (f.near other here)
  unfold rent
  rw [← Finset.sum_erase_add _ (fun k => fee j (witness j o s k) u) (Finset.mem_univ l),
      ← Finset.sum_erase_add _ (fun k => fee j (witness j o s k) v) (Finset.mem_univ l),add_assoc]
  refine add_le_add (Finset.sum_le_sum fun k _ => fee_mono j _ (le_self_add.trans lag)) jump

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
