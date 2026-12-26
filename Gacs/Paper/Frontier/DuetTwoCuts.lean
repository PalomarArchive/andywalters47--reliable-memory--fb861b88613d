module

public import Gacs.Paper.Frontier.DuetSeparatedWindows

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

theorem twoCuts : TwoCuts := by
  intro g j o y t z v r birth cap hit fee floor span warm endAt
  have past : v+j.s.high < r := lt_of_le_of_lt (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) warm
  rcases twoBanks birth cap hit fee floor span past endAt with old|⟨w,d,berth,pre,post,late⟩
  · exact .inl old
  refine .inr ⟨w,d,berth,pre,post,late,separatedWindows ?_⟩
  have size := (stages j.s).1
  have endW : w ≤ t := le_self_add.trans berth.le
  have last : z+288*j.s.high ≤ w := by
    have units : 3*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
    rw [mul_assoc] at fee berth
    have pos := NNReal.coe_nonneg j.s.high
    rify at fee berth units ⊢
    linarith only [fee,berth,units,pos]
  have wz : z ≤ w := le_self_add.trans last
  have rz : r ≤ z := le_self_add.trans endAt.le
  have vz := (le_self_add.trans past.le).trans rz
  have rw₀ := rz.trans wz
  have vw := endW.trans span
  have postWarm : z+20*j.s.high+267*j.s.high < z+288*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      ((limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1)) _
  have ready : z+20*j.s.high+j.s.high < w :=
    (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _).trans_lt (postWarm.trans_le last)
  have sheet : Cradle.Splice.Voted j o (z+20*j.s.high) w d := fun k site =>
    ⟨post k site,late k site⟩
  have postPaid := paidBirth birth hit (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  have later (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o (z+20*j.s.high) w := by
    obtain ⟨col,seen⟩ := (postPaid.short endW).check i site (pitch j o i) (by simp)
    exact ⟨(post i site).1,col,seen,(postPaid.short endW).span⟩
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v r := by
    have bound : r+20*j.s.high ≤ z :=
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num : (20:Time) ≤ 40000) zero_le) _).trans endAt.le
    obtain ⟨col,seen⟩ := sideColumn birth hit floor (rw₀.trans endW) i site (.inl bound)
    exact ⟨(pre i site).1,col,seen,rw₀.trans vw⟩
  obtain ⟨i,site,safe,_,_⟩ := shortBridge (g:=g) j o y 0 (by omega)
  have clean := sideColumn birth hit floor endW i site (.inr safe)
  have used := throughColumn sheet ready i site vw clean
  have watch : Cradle.Splice.Watched j (pitch j o i) o v w :=
    ⟨used.1,clean.1,clean.2,vw⟩
  have price := inGap watch past endAt last
  intro n loc m first
  have back := neighboursBound earlier warm le_rfl i m site first
  have forward := neighboursBound later postWarm last n i loc site
  omega

#print axioms twoCuts

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

