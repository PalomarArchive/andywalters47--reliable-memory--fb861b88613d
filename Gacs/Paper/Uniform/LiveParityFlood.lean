module

public import Gacs.Paper.Uniform.LiveParityJob

/-! §19.1. Propagation of one selected coefficient within
a small symbol. An outward wave of copies writes each destination
once. Neither endpoint reads across a symbol boundary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {src dst home : ℕ} (a : home < w)
  (e : dst < Slot.boxes) (p : Plays w x t w (flood src dst home))
include a e p

theorem reaches {z : ℕ} (b : i < w) (atDistance : i+z = home ∨ home+z = i) :
    x (t+z+1) i dst = x t home src := by
  induction z generalizing i with
  | zero =>
    have g : i = home := by omega
    subst i
    rw [p 0 (by omega) home a dst e,flood,written,send,ite_eq_left ⟨rfl,rfl⟩]
    rfl
  | succ z ih =>
    rw [p _ (by omega) i b dst e,flood,written,send,ite_eq_right (by omega)]
    rcases atDistance with l|r
    · rw [ite_eq_left l,actBit]
      exact ih (i := i+1) (by omega) (Or.inl (by omega))
    rw [ite_eq_right (by omega),ite_eq_left r,actBit]
    exact ih (i := i-1) (by omega) (Or.inr (by omega))

theorem delivered (b : i < w) : x (t+w) i dst = x t home src := by
  let z := i-home+(home-i)
  have d : i+z = home ∨ home+z = i := by unfold z;omega
  have g : z+1 ≤ w := by omega
  have endWave := p.block (g := fun y => flood src dst home (z+1+y))
    (show z+1+(w-(z+1)) ≤ w by omega) (fun _ _ => rfl)
  have after := endWave.unchanged e b (by
    intro j _
    rw [flood,written,send]
    split_ifs <;> first | rfl | omega)
  rw [show t+(z+1)+(w-(z+1)) = t+w by omega,← Nat.add_assoc] at after
  exact after.trans (reaches a e p b d)


end
end Gacs.Paper.Uniform.Live.Parity

