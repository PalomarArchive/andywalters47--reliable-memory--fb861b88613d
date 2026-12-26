module

public import Gacs.Paper.Time19.PressureAlready

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {a d R : ℕ} {f : ℕ → ℕ}

theorem Stamp.forward (after : a ≤ d) (before : d < (Stamp.series R f a).limit) :
    (Stamp.series R f d).start = (Stamp.series R f a).start ∧
    (Stamp.series R f d).limit = (Stamp.series R f a).limit := by
  induction d,after using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n _ ih =>
    obtain ⟨first,last⟩ := ih ((Nat.lt_succ_self _).trans before)
    rw [Stamp.series,Stamp.later,Stamp.roll]
    have far : n+1 ≠ (Stamp.series R f n).limit := by rw [last];exact before.ne
    let z := Stamp.series R f n
    by_cases due : n+2 = z.gate
    · rw [ite_eq_left due,ite_eq_right (show n+1 ≠ (z.changed (f n)).limit from far)]
      exact ⟨first,last⟩
    rw [ite_eq_right due,ite_eq_right far]
    exact ⟨first,last⟩

theorem Stamp.afterGate (after : a < d) (before : d < (Stamp.series R f a).limit)
    (gate : a+2 = (Stamp.series R f a).gate) :
    Stamp.series R f d = Stamp.series R f (a+1) := by
  have paid : a+1 ≤ d := after
  induction d,paid using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have early := (Nat.lt_succ_self _).trans before
    obtain ⟨first,last⟩ := Stamp.forward (show a ≤ n by omega) early
    have past : n+2 ≠ (Stamp.series R f n).gate := by
      rw [Stamp.gate,first,last]
      unfold Stamp.gate at gate
      omega
    have far : n+1 ≠ (Stamp.series R f n).limit := by rw [last];exact before.ne
    rw [Stamp.series,Stamp.later,ite_eq_right past,Stamp.roll,ite_eq_right far]
    exact ih (by omega) early

theorem Counting.belowLimit (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u) :
    datedAge e c k u + sizeAt e c k u < (col e.j c k.val u).core.val.stageEnd.val := by
  have pos : 0 < sizeAt e c k u := (h.read.1.ready seed ok.clear ok.cap le_rfl).2.2.1
  have lo := h.read.mature seed ok
  have due := h.read.2
  unfold threshold at due
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
