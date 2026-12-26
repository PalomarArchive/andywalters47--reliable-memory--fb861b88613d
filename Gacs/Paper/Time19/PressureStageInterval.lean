module

public import Gacs.Paper.Time19.PressureMeter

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

namespace Stamp
variable {f : ℕ → ℕ} {R a n : ℕ}

theorem interval (first : a ≤ n) (last : n < (series R f a).limit) :
    (series R f n).start = (series R f a).start ∧
    (series R f n).limit = (series R f a).limit := by
  induction n,first using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n _ ih =>
    obtain ⟨lo,hi⟩ := ih ((Nat.lt_succ_self n).trans last)
    have prior := last.ne.trans_eq hi.symm
    rw [series,later]
    split
    · have z : n+1 ≠ ((series R f n).changed (f n)).limit := prior
      rw [roll,ite_eq_right z]
      exact ⟨lo,hi⟩
    rw [roll,ite_eq_right prior]
    exact ⟨lo,hi⟩

theorem atLimit (first : a < (series R f a).limit) :
    (series R f (series R f a).limit).start = (series R f a).limit := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.zero_le a |>.trans_lt first))
  rw [eq] at first ⊢
  have hi := (interval (R:=R) (f:=f) (a:=a) (n:=n) (by omega) (by omega)).2
  have now : n+1 = (series R f n).limit := eq.symm.trans hi.symm
  rw [series,later]
  split
  · have z : n+1 = ((series R f n).changed (f n)).limit := now
    rw [roll,ite_eq_left z]
  rw [roll,ite_eq_left now]

end Stamp

theorem stands.phase (h : stands e c i b) (seed : Seeded) (ok : Ordered e c b) :
    (phaseTag e c i b).start ≤ datedAge e c i b ∧
    datedAge e c i b < (phaseTag e c i b).limit := by
  have valid := h.valid seed ok.cap ok.clear
  have positive := (h.ready seed ok.clear ok.cap le_rfl).2.2.1
  refine ⟨?_,(stampValid valid positive (huge g)).1⟩
  unfold phaseTag stamp Stamp.roll
  split
  · exact le_rfl
  exact valid.2.1

theorem boundary (seed : Seeded) (ok : Ordered e c b) (old : stands e c i t)
    (prior : t ≤ b) (live : stands e c i b) (age : datedAge e c i b = (phaseTag e c i t).limit) :
    (phaseTag e c i b).start = datedAge e c i b := by
  obtain ⟨f,rules⟩ := ok.rules
  have x : phaseTag e c i t = Stamp.series e.j.s.plan.R f (datedAge e c i t) := rules t prior i old
  have y : phaseTag e c i b = Stamp.series e.j.s.plan.R f (datedAge e c i b) := rules b le_rfl i live
  have endAt := (old.phase seed (ok.before prior)).2
  rw [x] at endAt age
  rw [y,age]
  exact Stamp.atLimit endAt

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
