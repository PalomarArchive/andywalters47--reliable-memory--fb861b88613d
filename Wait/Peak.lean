module

public import Wait.Column
public import Vote.Chosen

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.12. The pivot passes every age up to the summit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {q : j.RecoveryWindow}
  {a b t snap : Time} {i m n : ℕ}

theorem passHigh (z : Ascent q i t) (room : 400000000 ≤ j.s.plan.R)
    (low : j.s.compute ≤ n) (top : n+6*j.s.Q < j.s.U) : ∃ a, Gate q i t n a := by
  have start : heightAt j q.y i q.u < n := by
    have := z.start
    have pay := compute j.s room
    omega
  have stop : n < heightAt j q.y i t := by
    have late := z.summit
    change n < (stateRow j.r j.h q.y t i).age.val
    unfold Stage.beforeEnd at late
    omega
  let P := fun c => (j.A.F c).age.val < n
  obtain ⟨a,ua,last,_,high,earlier⟩ := Seventeen.firstExit (P:=P) (x:=point j q.y i)
    j.ground.regular.right j.ground.regular.finite z.life.first start (not_lt.mpr stop.le)
  have exactAge : heightAt j q.y i a ≤ n := by
    by_contra! big
    have run := z.life.during le_rfl ua.le last
    obtain ⟨b,c,ub,ca,call,before,_⟩ := sourceAt run
      (fun u l => (z.measured _ ⟨l.1,l.2.trans last⟩).2.1)
      n 0 (fun _ => ()) (fun _ => ()) (by
        intro g i l change
        obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g run l change
        exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
      start big
    exact (show heightAt j q.y i b < n from earlier b ub.le (call.before.trans_le ca)).ne before
  have eq := exactAge.antisymm (le_of_not_gt high)
  exact ⟨a,ua,lt_of_le_of_ne last (fun same => stop.ne (same ▸ eq.symm)),eq,earlier⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.passHigh
