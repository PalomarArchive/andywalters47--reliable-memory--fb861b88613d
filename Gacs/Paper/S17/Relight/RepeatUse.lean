module

public import Gacs.Paper.S17.Relight.RepeatWing

/-! §17.2. §17.2. One actual pair of flanks gives a short opening. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


variable {r : Rims j.s}

/-- The two old pieces give an address within eleven pitches
of every site, including the whole untrusted interval. -/
theorem flanked (q : e.Urgent i v a b) (f : funded j.s)
    (reg : e.Rising r v b) (grown : e.planted r a (start j v)) :
    cover j e.y (start j v) 17 := by
  have l := reg.L
  have h := reg.R
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have seed (m : ℕ) (on : m < j.s.Q) (outside : m < r.L ∨ r.R ≤ m) :=
    (survivor q f on (reg.cover m on outside).2.1 (safe grown ⟨on,outside⟩)).2
  intro k on
  by_cases out : k < r.L ∨ r.R ≤ k
  · exact ⟨k,on,seed k on out,by omega,by omega⟩
  by_cases left : k ≤ r.L-1+11
  · exact ⟨r.L-1,by omega,seed _ (by omega) (.inl (by omega)),by omega,by omega⟩
  exact ⟨r.R,by omega,seed _ (by omega) (.inr le_rfl),by omega,by omega⟩

/-- The early cluster is harmless in this branch unless some
unstruck position records two real losses by clearance. -/
theorem repeatBound : RepeatGoal := by
  intro p d j e i v a b r q f init big reg once after
  have grown := standing q f reg once
  have tips : ¬clipped e v a := by
    rintro ⟨m,on,tip,loss⟩
    have h := reg.L
    have k := reg.R
    unfold outer at tip
    have out : m < r.L ∨ r.R ≤ m := by omega
    exact loss.elim (reg.cover m on out).2.1 (safe grown ⟨on,out⟩)
  exact reached (n:=17) (u:=v+45490*j.s.high) q f init big rfl
    (deadline j v) (flanked q f reg grown) (afterLoss after) (paidTips q f tips after)

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
