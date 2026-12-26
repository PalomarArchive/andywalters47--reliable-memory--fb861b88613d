module

public import Gacs.Paper.Gap15.ClockOneRow

/-! G · §16.4 → §20.2. Two warm intervals suffice. Check one reference age at each side of the break. If the final row is still young, the winding allowance pays the break even without the comparison. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

def adjacentPeriods (b c t : Time) (m n : ℕ) :=
  (stateRow j.r j.h e.y b m).age.val ≤
    (stateRow j.r j.h e.y (EarlyStrip.margin j c) n).age.val + bridgeLimit j.s ∨
  (stateRow j.r j.h e.y t n).age.val ≤ bridgeLimit j.s

def separated :=
  ∃ a b c t m n, a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high ∧
    e.v ≤ t+(bridgeLimit j.s:Time)*j.s.high ∧
    e.interval a b m ∧ e.interval c t n ∧
    b ≤ c ∧ c ≤ b+(bridgeLimit j.s:Time)*j.s.high ∧ EarlyStrip.margin j c ≤ t ∧
    e.adjacentPeriods b c t m n

theorem choose_turn {c : Time} (ok : e.adjacentPeriods b c t m n) :
    ∃ l, age j.r j.h (e.seat m b) 0 ≤
        (stateRow j.r j.h e.y (EarlyStrip.margin j c) n).age.val + l*j.s.U + bridgeLimit j.s ∧
      age j.r j.h (e.seat n t) l ≤ j.s.U+bridgeLimit j.s := by
  have early : (stateRow j.r j.h e.y b m).age.val < j.s.U := Fin.isLt _
  have late : (stateRow j.r j.h e.y t n).age.val < j.s.U := Fin.isLt _
  simp only [age,zero_mul,add_zero]
  change ∃ l, (stateRow j.r j.h e.y b m).age.val ≤ _ ∧
    (stateRow j.r j.h e.y t n).age.val + l*j.s.U ≤ _
  rcases ok with h|h
  · exact ⟨0,by simpa only [zero_mul,add_zero] using h,by simp only [zero_mul]; omega⟩
  exact ⟨1,by rw [one_mul]; omega,by rw [one_mul]; omega⟩

theorem separate_bound (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (h : e.separated) : e.v+6*j.s.high < e.u+j.s.next.high := by
  obtain ⟨a,b,c,t,m,n,time,last,r,s,bc,span,late,compare⟩ := h
  have first := e.body f r
  have second := e.body f s
  have left := Nat.lt_of_succ_lt first.inside.2
  have right := Nat.lt_of_succ_lt second.inside.2
  have old := (first.before_cut left r.2.1 le_rfl).1
  have now := (second.before_cut right s.2.1 le_rfl).1
  obtain ⟨l,h,low⟩ := e.choose_turn compare
  have front : Timed j.r j.h e.u (e.seat m b) 0 (stripBudget j.s+bridgeLimit j.s) :=
    first.approach_end left time r.2.1
  have both := second.resume_end right front bc span (j.inside_radius old).le h late
  exact j.tail_bound room both (fits_join _ room) low (j.inside_radius now).le last


end Stage.Pending

end
end Gacs.Paper.Frontier
