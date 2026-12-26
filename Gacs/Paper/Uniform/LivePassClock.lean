module

public import Gacs.Paper.Uniform.LivePassRun

/-! §19.5. Delimit the clean information preparation in each of
the first two evaluation rounds. Physical call counts are used at
every boundary, including this site's own 65-call spatial offset. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

def ScheduleAt (x : ℕ → Thread) (length : ℕ) (job : ℕ → Action) :=
  ∀ ⦃l t : ℕ⦄ ⦃f : Action⦄, t ≤ length → l < t →
    (∀ a, l ≤ a → a < t → job a = f) → repeats f → runs f (x l) (x t)

theorem ScheduleAt.inside {x : ℕ → Thread} {u : ℕ} {j : ℕ → Action}
    (h : ScheduleAt x u j) {l len : ℕ} {work : ℕ → Action}
    (last : l+len ≤ u) (applyAt : ∀ i < len, j (l+i) = work i) :
    ScheduleAt (fun i => x (l+i)) len work := by
  intro a b f endAt lt bnd rep
  apply h (by omega) (by omega) _ rep
  intro k lo hi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ k by omega)
  rw [applyAt t (by omega),bnd t (by omega) (by omega)]

def job (v : Visit) (r k : ℕ) : Action :=
  if Eval.unit v.s ≤ k ∧ k < 2*Eval.unit v.s then setup v r (k-Eval.unit v.s) else id

def sampleAt (v : Visit) (x : ℕ → Thread) (r : Fin 3) (k : ℕ) :=
  shifted v x (Wave.origin v.s r + k)

def preparing (v : Visit) (x : ℕ → Thread) (r : Fin 3) (k : ℕ) :=
  sampleAt v x r (Eval.unit v.s+k)

namespace Flow
variable {v : Visit} {x : ℕ → Thread} (z : Flow v x) {r : Fin 3}
include z

theorem room (h : r.val < 2) :
    Wave.origin v.s r + Eval.span v.s + v.s.Q ≤ v.s.process := by
  have a := (v.phase z.paid).1
  have b : r.val*Eval.span v.s ≤ Eval.span v.s := by
    simpa using (Nat.mul_le_mul_right (Eval.span v.s) (show r.val ≤ 1 by omega))
  have c : 3*Eval.span v.s ≤ v.s.compute := by unfold Eval.span; omega
  have d : 4*Eval.unit v.s ≤ Eval.span v.s := by unfold Eval.unit; omega
  change 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s at a
  have e : v.s.process = v.s.compute + v.s.compute := rfl
  unfold Wave.origin
  omega

theorem rounds (h : r.val < 2) :
    ScheduleAt (sampleAt v x r) (Eval.span v.s) (job v r.val) := by
  intro l t f stop positive run rep
  have finish := z.room h
  unfold sampleAt
  have start : v.s.compute ≤ Wave.origin v.s r := Nat.le_add_right _ _
  apply z.interval (by omega) (by omega) (by omega) _ rep
  intro a lo hi
  let k := a - Wave.origin v.s r
  have charge := run k (by unfold k; omega) (by unfold k; omega)
  have val := Wave.active v.s v.addr r (t := day v a)
    (by rw [day,date_count]; omega) (by rw [day,date_count]; omega)
  rw [Wave.offset,day,date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  change (a-v.s.compute)%(v.s.compute/3) = k at rem
  change (a-v.s.compute)/(v.s.compute/3) = r.val at div
  rw [← charge]
  simp only [perform,clock,lu,hu,true_and,decide_true,div,rem,r.isLt,job]
  rfl

theorem runUp (h : r.val < 2) :
    ScheduleAt (preparing v x r) (Eval.unit v.s) (setup v r.val) := by
  apply ScheduleAt.inside (z.rounds h) (l := Eval.unit v.s)
  · unfold Eval.unit; omega
  intro k small
  rw [job,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem first :
    ScheduleAt (preparing v x 0) (6*v.legalPeriod) (setup v 0) := by
  have y : ScheduleAt (preparing v x 0) (Eval.unit v.s) (setup v 0) := z.runUp (r := 0) (by decide)
  have p : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase z.paid).1
  intro l t f last
  exact y (by omega)

end Flow

end
end Gacs.Paper.Uniform.Live.Systematic
