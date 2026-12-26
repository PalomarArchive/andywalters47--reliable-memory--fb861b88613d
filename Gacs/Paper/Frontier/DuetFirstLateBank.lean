module

public import Gacs.Paper.Frontier.DuetFirstLag

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

theorem firstLateBank : FirstLateBank := by
  intro g j o t init birth cap late
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  let M := (j.s.Q:Time)*j.s.high
  have unit : j.s.high ≤ M := le_mul_of_one_le_left zero_le (by
    exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
  have age : 10000000*M < t := by
    rw [←mul_assoc]
    exact firstLag init birth cap
  obtain ⟨a,cut⟩ := exists_add_of_le (show 2200*M ≤ t from
    (mul_le_mul_of_nonneg_right (by norm_num : (2200:Time) ≤ 10000000) zero_le).trans age.le)
  rw [add_comm] at cut
  let w := a+367*M
  let p := a+900*M
  let u := a+1700*M
  have floor : 2*j.s.high ≤ a := by
    rify at cut unit age pos ⊢
    linarith only [cut,unit,age,pos]
  have span : t ≤ a+reachSpan j.s := by
    unfold reachSpan;rw [mul_assoc,cut]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have warm : a+267*j.s.high < w :=
    add_lt_add_right (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num : (267:Time) < 367) pos)
      (mul_le_mul_of_nonneg_left unit zero_le)) _
  have fee : w+oldLag j.s j.s.Q = p := by unfold w p oldLag M;ring
  have pu : p ≤ u := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have spent : u+500*(j.s.Q:Time)*j.s.high = t := by
    rw [cut,mul_assoc]; change u+500*M = _
    unfold u;ring
  have short : u ≤ p+800*(j.s.Q:Time)*j.s.high := by
    rw [mul_assoc]; change u ≤ p+800*M
    apply le_of_eq;unfold p u;ring
  have past : a+j.s.high < p := (add_le_add_right (le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 267)) _).trans_lt (warm.trans_le (le_self_add.trans fee.le))
  obtain ⟨i,site,dry⟩ := remote birth
  have area : Search j.s j.L j.h (pitch j o i) a t := ⟨dry,floor,span⟩
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground dry floor span
  rcases realFork (g:=g) j funds site row (fun y near =>
      ⟨scan y near,fun _ range => j.see area near range.1 range.2⟩)
      span past pu spent short with old|⟨x,base,mature⟩
  · exact .inl old
  have cost : p+1300*(j.s.Q:Time)*j.s.high ≤ t := by
    rw [cut,mul_assoc];change p+1300*M ≤ _
    apply le_of_eq; unfold p;ring
  have window : Cradle.Splice.Survey j o a p := fun k on =>
    ⟨lateDry birth late cost k on,floor,(le_self_add.trans cost).trans span⟩
  refine .inr ⟨a,w,_,?_,warm,Cradle.Splice.dated j funds window base mature warm fee⟩
  rw [cut,mul_assoc];change w+1833*M = _
  unfold w;ring

#print axioms firstLateBank

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

