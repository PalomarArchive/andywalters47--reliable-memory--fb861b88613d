module

public import Gacs.Paper.Frontier.DuetVisitFull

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


/-- At a home member site the actual read address is fixed by the pitch. -/
theorem pitchIndex (here : belonging j.A o (pitch j o i) a) :
    index (atCell j.A ⟨pitch j o i,a⟩).toHead = (i:ℤ) := by
  have law : Twelve.legal (atCell j.A ⟨pitch j o i,a⟩).toHead := (j.data _ _).core.property
  have eq := ((Twelve.placed _ _ law).1 here.2).trans here.1
  change o+(i:ℤ)*j.s.B - index (atCell j.A ⟨pitch j o i,a⟩).toHead*j.s.B = o at eq
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  exact mul_right_cancel₀ pos.ne' (show _ * (j.s.B:ℤ) = _ * (j.s.B:ℤ) by omega)

/-- The uninterrupted interval pays for all real neighborhood tests.
Delay the first eligible read by two dwells so the three-dwell
support check does not reach behind the survey. -/
theorem visitTests (dry : Dry (g:=g) j o t) (left : i < j.s.Q)
    (after : 4*j.s.high ≤ a) (short : b ≤ a+3200400*j.s.high) (endAt : b ≤ t)
    (full : ∀ z ∈ Set.Icc a b, belonging j.A o (pitch j o i) z)
    (time : a+2*j.s.high ≤ b) :
    FrontTests j.A (pitch j o i) (a+2*j.s.high) b ∧
    MemberRun j.A (pitch j o i) (a+2*j.s.high) b := by
  have old : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans after
  have span : b ≤ a+reachSpan j.s := by
    apply short.trans
    unfold reachSpan
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3200400 ≤ 10000000*j.s.Q by have := (stages j.s).1;omega))
      zero_le) _
  have test : FrontTests j.A (pitch j o i) (a+2*j.s.high) b := by
    refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      (after.trans le_self_add),?_⟩
    intro y near v order last
    have small : |y-pitch j o i| ≤ (j.s.B:ℤ) := by
      rcases near with rfl|⟨r,rfl⟩
      · simp
      change |Ten.shift _ r j.s.B - _| ≤ _
      cases r <;> simp [Ten.shift]
    have date : a < v+j.s.high := by
      change a+2*j.s.high < v+3*j.s.high at order
      rw [show v+3*j.s.high = v+j.s.high+2*j.s.high by ring] at order
      exact lt_of_add_lt_add_right order
    exact strip_test (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl
      (dry _ endAt i left) old span (y:=pitch j o i) (by simp) small date last
  refine ⟨test,j.ground,time,?_,?_⟩
  · intro v q
    exact (full v ⟨le_self_add.trans q.1,q.2⟩).2
  intro v q
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact (test.test _ (.inl rfl) v (q.1.trans_lt
    (lt_add_of_pos_right _ (mul_pos (by norm_num) pos))) q.2).2

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

