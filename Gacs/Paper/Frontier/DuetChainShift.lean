module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainStock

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

theorem shifted (birth : j.startBirth) (dry : Dry (g:=g) j o t)
    (gap : AfterGap (g:=g) j o x b)
    (floor : 2*j.s.high ≤ a) (start : a+267*j.s.high < w)
    (date : w+1033*(j.s.Q:Time)*j.s.high = b) (voted : Cradle.Splice.Voted j o a w dye)
    (stock : LastStock (g:=g) j o b t q n) (first : q ≤ v)
    (endAt : v ≤ q+9000000000*j.s.high) (last : v ≤ t)
    (on : i < j.s.Q) (close : |(i:ℤ)-n| ≤ 64)
    (mem : belonging j.A o (pitch j o i) v) : posAge j (pitch j o i) v ≤ 1000000000000 := by
  obtain ⟨stamp,_,bill,_⟩ := stockDates stock date
  have warm : 2*j.s.high ≤ w := floor.trans (le_self_add.trans start.le)
  have ok : 100000*j.s.high ≤ q := (mul_le_mul_of_nonneg_right
    (by norm_num : (100000:Time) ≤ 100002) zero_le).trans (le_add_self.trans stamp)
  obtain ⟨u,sum⟩ := exists_add_of_le ok
  rw [add_comm] at sum
  have wu : w ≤ u := le_of_add_le_add_right
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (100000:Time) ≤ 100002) zero_le) _).trans (stamp.trans sum.le))
  have elapsed : v ≤ u+10000000000*j.s.high := by
    apply endAt.trans
    rw [sum,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have read : StockRead (g:=g) j o u v := by
    refine ⟨birth,coverage (fun z h => dry z (h.trans last)),warm.trans wu,elapsed,?_,?_⟩
    · apply elapsed.trans
      rw [reachSpan]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show 10000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le) _
    intro y z range member
    obtain ⟨k,site,rfl⟩ := Cradle.Splice.spot member
    exact (stockYoung dry floor start (wu.trans range.1) (range.2.trans last) voted
      ((range.2.trans endAt).trans_lt bill) site member).trans_le (by have := Cradle.Glass.half j.s;omega)
  refine ageTrace read mem on (le_self_add.trans (sum.ge.trans first)) ?_
  intro y near z range
  apply wideEmpty stock date dry gap warm (first.trans last) sum.symm _ range
  have bound : |pitch j o i-pitch j o n| ≤ 64*(j.s.B:ℤ) := by
    rw [show pitch j o i-pitch j o n = ((i:ℤ)-n)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right close (by positivity)
  refine (abs_sub_le _ (pitch j o i) _).trans ((add_le_add near bound).trans ?_)
  rw [←add_mul]
  norm_num

/-- A stock pitch can always be moved to a continually held
wing without exceeding the extended range of the initial inspection. -/
theorem wingAt (j : MachineStage g) (o : ℤ) (on : n < j.s.Q) :
    ∃ i < j.s.Q, |(i:ℤ)-n| ≤ 64 ∧ ∃ D, aimed j.s o (pitch j o i) D 64 := by
  by_cases low : (n:ℤ)+64 ≤ Twelve.center j.s
  · exact ⟨n,on,by simp,true,aimPitch on low⟩
  by_cases high : Twelve.center j.s+64 ≤ n
  · exact ⟨n,on,by simp,false,aimPitch on high⟩
  have big := reach_modulus j.s
  rcases le_total (n:ℤ) (Twelve.center j.s) with l|r
  · refine ⟨slot j.s 0,slotIn _ (by omega),?_,true,aimPitch (slotIn _ (by omega)) ?_⟩
    · rw [abs_le];unfold slot;unfold Twelve.center at *;omega
    change (slot j.s 0:ℤ)+64 ≤ Twelve.center j.s
    unfold slot;unfold Twelve.center at *;omega
  refine ⟨slot j.s 128,slotIn _ le_rfl,?_,false,aimPitch (slotIn _ le_rfl) ?_⟩
  · rw [abs_le];unfold slot;unfold Twelve.center at *;omega
  change Twelve.center j.s+64 ≤ (slot j.s 128:ℤ)
  unfold slot;unfold Twelve.center at *;omega


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

