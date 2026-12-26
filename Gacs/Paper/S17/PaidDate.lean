module

public import Gacs.Paper.S17.CounterRecord
public import Gacs.Paper.S17.LastPrice

/-! §16.4 → period lower bound in §20. Charge every cold surviving member on an actual read. Finish is priced with the same timer as March. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
open Control
variable {s : Level} {p : Input (Control.S s)} {d : Control.D s}

/-- The coupled table itself realizes one of the zero-cost
steps on every cold member continuation, without a separate
assumption on the age, program or current timer. -/
theorem cold_price (h : Follows p d) (l : p.center.2.kind = .member)
    (m : d.kind = .member) (free : (cells p).center.frozen.val = 0) :
    LastPrice p.center.2.repair.age d.repair.age p.center.2.marchWait d.marchWait ∨
    (shoulderMarch (cells p) p.center.2.marchWait).1.age = d.repair.age ∧
      (shoulderMarch (cells p) p.center.2.marchWait).2 = d.marchWait := by
  have old : p.center.2.kind.live := by rw [l]; trivial
  have live : d.kind.live := by rw [m]; trivial
  have stay : Control.continuing p (change p) := ⟨old,h.kind ▸ live⟩
  have age := congrArg Head.age (h.head live.1)
  have count : d.marchWait = if ending p then loaded p₁ else marchClock p := by
    obtain ⟨v,rfl⟩ := h.on live.1
    rw [put_march]
    change (if Control.continuing p (change p) then _ else _) = _
    rw [ite_eq_left stay]
  rcases (h.survivor old live).2 with ⟨n,e⟩|⟨f,k,e⟩
  · rw [e] at age
    change d.repair.age = ageOut p at age
    rw [ageOut,ite_eq_right (fun z => z.2 free),movement,marchStep_eq] at age
    rw [ite_eq_right n,march_member p l] at count
    split at count
    · rename_i g
      have eq := Thirteen.stationary (cells p) p.center.2.marchWait (.inr g.1)
      exact .inl ⟨g.1,.inl ⟨age.trans (congrArg (fun a : Cell s => a.age) eq),count⟩⟩
    rw [movement,marchStep_eq] at count
    exact .inr ⟨age.symm,count.symm⟩
  rw [e] at age
  rw [ite_eq_left f] at count
  have alive : (cells p).center.doomed = false :=
    Bool.eq_false_iff.mpr (fun g => k (.inl g))
  exact .inl ⟨f.1,.inr ⟨congrArg Fin.val age,f.2.2.2.2.2.1 l alive,count⟩⟩

end
end Gacs.Paper.Seventeen
