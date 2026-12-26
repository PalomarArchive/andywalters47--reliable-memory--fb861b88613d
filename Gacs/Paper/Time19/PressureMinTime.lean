module

public import Gacs.Paper.Time19.PressureLeadTime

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

def prepaid {s : Level} (A n : ℕ) (d : D s) :=
  d.kind = .germ ∧ p₁*d.core.val.age.val + 1 ≤ p₁*A + n + d.marchWait.val

theorem prepaid.step {s : Level} {v : Input (Control.S s)} {d : D s} {A n : ℕ}
    (h : prepaid A n v.center.2) (step : Follows v d) (live : d.kind = .germ) :
    prepaid A (n+1) d := by
  obtain ⟨age,count⟩ := marchData step h.1 live
  refine ⟨live,?_⟩
  have prior := h.2
  by_cases moved : (march (cells v) v.center.2.marchWait).1 = (cells v).center
  · rw [moved] at age
    have same : d.core.val.age = v.center.2.core.val.age := age
    rw [same,count]
    have cost := march_spent v
    omega
  have last := advance (i:=v) h.1
  rw [←(readout step h.1 live).2.1] at last
  have fired := ((Thirteen.moves _ _).mp moved).1
  have reset : d.marchWait.val = p₁ :=
    congrArg Fin.val (count.trans (marchPaid moved))
  have small := Nat.mul_le_mul_left p₁ last
  rw [Nat.mul_add,mul_one] at small
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
