module

public import Channel.Out

/-! §§19.5, 21.4. A cell inside an upper body has the color which its row showed at the capture of the present upper letter. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z y : ℤ} {t r : Time}

/-- The ground near a body is clean back to the capture of its letter. -/
theorem still.guard_from (dry : still j z t) (l : t ≤ r+2*j.s.next.high+(Nineteen.lookback j.s:Time)) (h : r ≤ t+(Nineteen.lookback j.s:Time))
    (size : (Nineteen.lookback j.s:Time)+3*j.s.high ≤ j.s.next.high) (y1 : z ≤ y) (y2 : y < z+(j.s.next.B:ℤ)) :
    Fourteen.guard j.M j.h y r true := by
  have B := wide_body j
  apply Fourteen.cover
  rintro w lo hi ⟨x,side,bad⟩
  have m := Ten.in_I.mp side
  simp only [ite_true] at m
  change 10*y-31*(j.s.B:ℤ) ≤ 10*x ∧ 10*x < 10*y+41*(j.s.B:ℤ) at m
  have lo' : r ≤ w+4*j.s.high := lo.le
  have hh : j.s.high ≤ j.s.next.high := (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)).trans (le_add_self.trans size)
  refine dry x (by omega) (by omega) w ?_ ?_ bad
  · calc t ≤ r+2*j.s.next.high+(Nineteen.lookback j.s:Time) := l
      _ ≤ (w+4*j.s.high)+2*j.s.next.high+(Nineteen.lookback j.s:Time) := by gcongr
      _ = w+2*j.s.next.high+((Nineteen.lookback j.s:Time)+3*j.s.high)+j.s.high := by ring
      _ ≤ w+2*j.s.next.high+j.s.next.high+j.s.next.high := by gcongr
      _ = w+4*j.s.next.high := by ring
  · refine hi.trans ((add_le_add_left h _).trans ?_)
    rw [add_assoc]
    exact add_le_add_right size _
end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z y : ℤ} {t : Time}

/-- **The color of a cell inside an upper body is the color of its row at the capture of the upper letter.** -/
theorem capture_color (dry : still j z t) (late : 5*j.s.next.high ≤ t) (on : lasting j z t) (here : j.present y t)
    (y1 : z ≤ y) (y2 : y < z+(j.s.next.B:ℤ)) :
    ∃ c : ℕ, captures j.r j.h z (c:Time) ∧
      decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (c:Time)) ∧
      ∃ i < j.s.Q, (j.markAt y t).color = (stateRow j.r j.h z (c:Time) i).color := by
  obtain ⟨c,e,cap,ct,tc,te,et,_,word,all⟩ := below_from g dry late on
  obtain ⟨_,_,_,_,i,iQ,pl,_⟩ := inside_row g dry late on here y1 y2
  refine ⟨c,cap,word,i,iQ,?_⟩
  have at' : y = pt j z (i:ℤ) := pl
  have run : MemberRun j.A y (c:Time) t := ⟨j.ground,ct,fun a h => by
      have := (all (i:ℤ) (by omega) (by omega) a h.1 (h.2.trans te.le)).1
      rwa [← at'] at this,fun a h => dry.guard_from (tc.trans (by gcongr; exact h.1)) (h.2.trans le_self_add) (short_look g j).1 y1 y2⟩
  refine (run_color run).trans ?_
  conv_lhs => rw [pl]
  rfl

#print axioms capture_color
end
end Gacs.Paper.SteadyBirth
