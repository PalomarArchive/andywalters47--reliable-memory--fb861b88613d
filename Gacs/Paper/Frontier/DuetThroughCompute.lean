module

public import Gacs.Paper.Frontier.DuetLongRetention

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

theorem throughCompute : ThroughCompute := by
  intro g j o X a w t b d m clear dry init owner row floor ready date quote voted soon
  have past : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt ready
  have stop : w ≤ t := le_self_add.trans (date.le.trans owner.2.1)
  obtain ⟨v,book,two⟩ := studio init (fun y l => dry y (l.trans stop)) past voted
  have shield := longShelter clear dry owner row floor ready date quote voted
  intro f away k i
  let A := Ribbon.receiver305 g
  have ed := issued clear dry owner row floor ready date quote voted f away k
  have ahead := floor.trans (le_self_add.trans past.le)
  have watch : Watch (a:=A) j o i w t := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l site u early cone
      have area : Search j.s j.L j.h (pitch j o l) u u :=
        ⟨dry _ cone.date l site,ahead.trans early.le,le_self_add⟩
      exact j.see area (by exact (show ∀ x y : ℤ, x = y → ∀ n : ℕ, 25 * |x-y| ≤ (n:ℤ) by intros x y e n;simp [e]) _ _ rfl _) le_rfl le_rfl
    intro l site
    have z := ((voted l site).1.1 w past le_rfl).1
    exact ⟨z.live,z.former⟩
  have timely : Timely (a:=A) j o i w t := by
    intro y range x live off age
    have mat : Mature (atCell j.A ⟨x,y⟩) (15000000*j.s.Q) := by
      refine ⟨live,off,?_⟩
      change j.s.U-1 ≤ posAge j x y + _
      unfold Rain.base at age
      exact (show ∀ u a q : ℕ, u-10496*q ≤ a → u-1 ≤ a+15000000*q by
        intros;omega) _ _ _ age
    have home := ed.old (x:=x) ⟨0,by decide,by simp [x,i];rfl⟩ range mat
    have price := ed.stretch.span x ⟨0,by decide,by simp [x,i];rfl⟩ _ range.2 home mat
    have order := (limits j.s).2.2.2.1
    have less : j.s.low / 4 ≤ j.s.high :=
      (div_le_self zero_le (by norm_num : (1:Time) ≤ 4)).trans order
    apply (add_le_add price less).trans
    rw [add_right_comm _ (reachSpan j.s)]
    rw [add_assoc a,add_comm (2 * _)]
    apply add_le_add_left _ _
    apply le_trans _ ready.le
    apply add_le_add_right
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have inside : Stage.inside j.s i Curtain.radius := (clear.2 f away k).1
  have left₀ : 0 < i := lt_of_le_of_lt (Nat.zero_le _) inside.1
  have right₀ : i+1 < j.s.Q := lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_add_right _ _)) inside.2
  exact (Cradle.Glass.longRetention A j
    ⟨fun l ok => book.clear l ok w ⟨book.inside.le,le_rfl⟩,book.high⟩ (i:=i) left₀ right₀
    stop timely watch (shield f away k) (Scalar.rail j.s f)).trans
    (Cradle.Glass.dated A j book two f k)
#print axioms throughCompute

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

