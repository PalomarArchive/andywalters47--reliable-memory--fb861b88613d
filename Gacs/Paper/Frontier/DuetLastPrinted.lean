module

public import Gacs.Paper.Frontier.DuetShortWrite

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

theorem lastPrinted : LastPrinted := by
  intro g j o y t z mask clear init birth cap hit short
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 100000*j.s.high ≤ (j.s.Q:Time)*j.s.high := by
    have room : 400000000 ≤ j.s.plan.R :=
      (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
    have big : 100000 ≤ j.s.Q := by
      unfold Twelve.Level.Q Eleven.Q
      exact le_trans (by omega : 100000 ≤ j.s.plan.R)
        (Nat.le_self_pow (by omega : j.s.n+2 ≠ 0) _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast big) zero_le
  have late (y' : ℤ) (z' : Time) (other : hitAt j.s j.L j.h o 0 false y' z') :
      t ≤ z'+1200*(j.s.Q:Time)*j.s.high := by
    have guard := birth.2
    have dist : |y-y'| < 4*(j.s.next.B:ℤ) := by
      have c := Ten.in_I.mp hit.1
      have b := Ten.in_I.mp other.1
      simp only [Bool.false_eq_true,ite_false] at c b
      rw [abs_lt];omega
    have close := (Twenty.grouped j.r j.h guard hit other dist).2
    unfold Twenty.narrow at close
    have same := (abs_lt.mp close).2
    rw [mul_assoc]
    rify at short high wide ⊢
    linarith only [same,short,high,wide]
  rcases firstLateBank init birth cap late with old|⟨a,w,d,date,warm,paid⟩
  · exact .inl old
  obtain ⟨b,floor,ready,span,voted⟩ := sealedBank init birth cap date warm paid
  have stop : w ≤ t := le_self_add.trans date.le
  have before : w+20*j.s.high ≤ z := by
    rw [mul_assoc] at date
    rify at short high wide date ⊢
    linarith only [short,high,wide,date]
  exact .inr ⟨_,shortWrite clear init birth cap hit short floor ready before stop span voted⟩

#print axioms lastCone
#print axioms lastPrinted

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

