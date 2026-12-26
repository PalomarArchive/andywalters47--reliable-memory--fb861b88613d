module

public import Gacs.Paper.Frontier.DuetStartAssembly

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

theorem postReserve (quiet : NoHit (g:=g) j o) (before : v ≤ j.s.next.high) :
    Nineteen.reserve j.s j.L j.h o v := by
  have phase : 3*j.s.high ≤ j.s.next.high := by
    have huge := Eleven.large_factors j.s.plan.large j.s.n
    have fit : 3 ≤ Eleven.hiFactor j.s.plan.R j.s.n :=
      le_trans (by decide : 3 ≤ 23) (huge.1.trans (huge.2.1.trans huge.2.2.1))
    change _ ≤ (Eleven.upper j.s.plan.R (j.s.n+1):Time)
    rw [Eleven.upper,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast fit) zero_le
  rintro y _ edge ⟨z,near,bad⟩
  apply quiet z y
  refine ⟨near,⟨?_,?_⟩,bad⟩
  · have positive := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
    positivity
  rw [zero_add]
  refine edge.trans ((add_le_add before phase).trans ?_)
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

theorem markYoung (dry : Dry (g:=g) j o t)
    (floor : 2*j.s.high ≤ a) (ready : a+267*j.s.high < w)
    (start : w ≤ v) (last : v ≤ t) (voted : Cradle.Splice.Voted j o a w dye)
    (soon : v < w+(j.s.compute:Time)*j.s.low) (on : i < j.s.Q) (row : members j.r j.h o v) :
    posAge j (pitch j o i) v < j.s.compute := by
  let A := Ribbon.receiver305 g
  have past : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt ready
  have ahead := floor.trans (le_self_add.trans past.le)
  have watch : Watch (a:=A) j o i w v := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l site u early cone
      have area : Search j.s j.L j.h (pitch j o l) u u :=
        ⟨dry _ (cone.date.trans last) l site,ahead.trans early.le,le_self_add⟩
      exact j.see area (by exact (show ∀ x y : ℤ, x = y → ∀ n : ℕ, 25 * |x-y| ≤ (n:ℤ) by intros x y e n;simp [e]) _ _ rfl _) le_rfl le_rfl
    intro l site
    have z := ((voted l site).1.1 w past le_rfl).1
    exact ⟨z.live,z.former⟩
  have paid := regrants A j watch i on v start (by simp [Cradle.Glass.arrives]) (Sprout.stamped row.cohort on)
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

