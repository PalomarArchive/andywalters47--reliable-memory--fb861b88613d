module

public import Gacs.Paper.S17.BackArm

/-! G → 16.3. Extract the member ancestry through every possible chain of deaths and new 14.20 activations. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Actual local table checks suffice for the entire chain.
Leaving the tested strip remains an explicit stopping case. -/
theorem trace {P : Set ℤ} (law : Protocol p)
    (clk : ClearClock p Gap15.Boundary.clearDelay) (orders : germOrders A)
    (scan : ∀ x ∈ P, Column A x a b) (mem : belonging A o x t)
    (l : a ≤ t) (e : t ≤ b) (budget : byTime s a t m) (slack : stopAt s+m < s.U-1) :
    Nonempty (Return p P a o x t) := by
  induction m generalizing x t with
  | zero =>
    have z : t ≤ a := by simpa [byTime] using budget
    exact ⟨⟨⟨x,t⟩,⟨l,le_rfl⟩,mem,fun _ _ h => (h.1.not_ge (h.2.trans z)).elim,
      0,.root,0,by simpa,by omega⟩⟩
  | succ m ih =>
    by_cases end' : x ∈ P → Column.unbroken A x a t
    · exact ⟨⟨⟨x,t⟩,⟨l,le_rfl⟩,mem,end',0,.root,0,by simpa,by omega⟩⟩
    push Not at end'
    have c := (scan x end'.1).short e
    obtain ⟨u,v,j,k⟩ := c.broken law.table orders budget slack mem end'.2
    have lag := k.read.trans k.latest
    obtain ⟨prev⟩ := ih (k.parent law.table c) k.first.le
      (le_self_add.trans (lag.trans e)) (budget.spend lag) (by omega)
    exact Return.more law clk c k prev

/-- The exact number of charged arm releases controls the
physical displacement regardless of the order of the moves. -/
theorem Return.expenditure {P : Set ℤ} (k : Return p P a o x t) :
    a+((k.paid*healSpan:ℕ):Time)*(growDelay*s.low) ≤ t ∧
    |k.old.x-x| ≤ ((healSpan+k.paid*healSpan:ℕ):ℤ)*s.B := by
  constructor
  · have h := k.timePaid
    unfold Gap15.Boundary.clearDelay at h
    push_cast at h ⊢
    rwa [mul_assoc,← mul_assoc (healSpan:Time)]
  · have bound : k.length ≤ healSpan+k.paid*healSpan :=
      k.lengthPaid.trans (Nat.add_le_add_right (load_bound p _) _)
    exact k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity))

end
end Gacs.Paper.Seventeen.Locus
