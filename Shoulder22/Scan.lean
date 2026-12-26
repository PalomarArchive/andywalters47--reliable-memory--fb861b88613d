module

public import Shoulder22.Earlier
public import Shoulder22.Far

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
theorem endpoint (j : MachineStage g) (o X : ℤ) :
    ∃ i < j.s.Q, (j.s.next.B:ℤ) ≤ 4*|X-pitch j o i| := by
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
  · exact ⟨0,by omega,far⟩
  refine ⟨j.s.Q-1,by omega,?_⟩
  have h := abs_sub_le (pitch j o (j.s.Q-1)) X (pitch j o 0)
  rw [dist,abs_sub_comm _ X] at h
  have bound := le_abs_self ((j.s.next.B:ℤ)-j.s.B)
  omega

namespace Route
variable (route : Route j e c X z x b)
include route

theorem outerStock (pad : c+2*j.s.high ≤ p)
    (date : p+50*halfRead j.s=b) (short : e.v ≤ b+1300*halfRead j.s) :
    ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q) := by
  obtain ⟨d,eq⟩ := exists_add_of_le (le_add_self.trans pad)
  rw [add_comm] at eq
  have cd := le_of_add_le_add_right (pad.trans eq.le)
  have floor := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 4) zero_le).trans (route.earlyFloor.le.trans cd)
  obtain ⟨i,on,far⟩ := endpoint j e.x X
  refine farStock route.owner on eq.symm date short ?_
  intro Y near
  have safe : Frontier.Quiet j.s j.L j.h Y d e.v := by
    intro y close q start done bad
    have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
      rw [(limits j.s).1,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
    have tri := abs_sub_le y Y (pitch j e.x i)
    have reach := in_reach (o:=e.x) (y:=y) j on (by omega)
    have head : c < q+8*j.s.high := cd.trans_lt (start.trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    have hit := (route.cluster.close ⟨reach,head,done,bad⟩).1
    have chain := abs_sub_le X y (pitch j e.x i)
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    unfold Restore.near at hit
    have short : |X-y| ≤ 12*(j.s.B:ℤ) := by rw [abs_le];omega
    omega
  exact ⟨j.quiet_column safe floor,fun _ h => j.quiet_see safe floor h.1 h.2⟩

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
