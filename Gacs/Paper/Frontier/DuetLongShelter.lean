module

public import Gacs.Paper.Frontier.DuetLongGerm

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

open Sprout
variable {τ : ℕ → Time}

theorem reachOffset (s : Level) {r : ℕ} (ok : Scale s.plan r)
    (width : s.plan.h = 129) (f : Scalar.Symbols s) (k : Scalar.Bits s r)
    (cut : Stage.inside s (Caller.offset s f k) Curtain.radius) :
    700 < Caller.offset s f k ∧ (Caller.offset s f k:ℤ)+900 < center s := by
  have left : 700 < Caller.offset s f k :=
    (by decide : 700 < Curtain.radius).trans cut.1
  have a : k.val < 54*s.P := k.isLt.trans_eq (Height.width s ok)
  have b := Nat.mul_le_mul_right (54*s.P) f.isLt
  rw [Nat.succ_mul,Nat.mul_comm f.val] at b
  change 54*s.P*f.val+54*s.P ≤ (Height.checks s + 8)*(54*s.P) at b
  have lim := Recover.packed s ok width
  unfold carrierWidth at lim
  have outer := cut.1
  unfold Curtain.radius Caller.offset Scalar.index at outer
  unfold Caller.offset Scalar.index Twelve.center
  omega


theorem issued (clear : FirstShield (g:=g) j o t scar) (dry : Dry (g:=g) j o t)
    (owner : LastOwner (g:=g) j o x b t) (row : cohort j.r j.h o t)
    (floor : 2*j.s.high ≤ a) (ready : a+267*j.s.high < w)
    (date : w+1033*(j.s.Q:Time)*j.s.high = b) (quote : b = a+1200*(j.s.Q:Time)*j.s.high)
    (voted : Cradle.Splice.Voted j o a w dye)
    (f : Scalar.Symbols j.s) (away : Twenty.outside scar f.val)
    (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    Edition (g:=g) j o (Caller.offset j.s f k) (a+2*j.s.high) w t := by
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k (clear.2 f away k).1
  have aisle := unbounded clear dry owner row floor ready date quote voted f away k
  refine ⟨left,right,row,aisle,?_,?_,fun l site => (voted l site).2⟩
  · have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have w₀ := NNReal.coe_nonneg ((j.s.Q:Time)*j.s.high)
    rw [mul_assoc] at date quote
    rw [mul_assoc 500]
    rify at date quote high w₀ ⊢;linarith only [date,quote,high,w₀]
  intro z _ q l h
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  apply noRelapse dry terminal owner z q _ h
  apply le_trans _ l
  rw [quote,add_assoc,←add_mul,←add_mul]
  exact add_le_add le_self_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)

theorem longShelter : LongShelter := by
  intro g j o X a w t b d m clear dry owner row floor ready date quote voted
  have quiet := longGuard clear dry owner row floor ready date quote voted
  have early : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt ready
  intro f away k τ window fired q read lag fail
  let i := Caller.offset j.s f k
  let x := pitch j o i
  rcases le_total q w with le|le
  · have eq : j.data x w = j.data x q :=
      congrArg (fun c => (j.cell c).2) (read.held w le window.1)
    have site := (clear.2 f away k).1.2
    have live := voted i (by unfold i;omega)
    have cell := (live.1.1 w early le_rfl).1
    have low : (j.data x q).kind.live ∧ (j.data x q).kind ≠ .member := by
      rw [←eq]
      exact ⟨cell.live,cell.former⟩
    rcases fail with a|b|c
    · exact low.1.2 a.1
    · exact low.2 b.1
    have age : posAge j x w = posAge j x q :=
      congrArg (fun m => m.core.val.age.val) eq
    have funds : 400000000 ≤ j.s.plan.R := room_of_width j.s (Assembly.receiver.room g)
    exact c.2.2.2.1.not_ge ((Cradle.Glass.after (Ribbon.receiver305 g).scale funds
      ⟨j.s,(j.data x q).core.val.addr.val,305⟩ rfl rfl).trans (live.2.trans_eq age))
  have ed := issued clear dry owner row floor ready date quote voted f away k
  rcases fail with loss|rival|second
  · exact quiet f away k τ window fired q read lag le loss.1 loss.2
  · exact rival.2.1 (longForeign ed ⟨le,read.before.le.trans window.2⟩ rival.1).1
  exact longGerm ed q ⟨le,read.before.le.trans window.2⟩ second.1 second.2.2.1 second.2.2.2.1

#print axioms longShelter

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

