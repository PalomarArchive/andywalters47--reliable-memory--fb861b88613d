module

public import Gacs.Paper.S17.WatchRear
public import Gacs.Paper.S17Control

/-! 17.2 → Waiting.safe. A sufficiently deep supported donor issues no death call. This is the branch of the actual step before a grant, with an exposed front and live support only on the other side. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- The actual death callers all stand down for this donor.
The first branch of the member's own flag is then reset. -/
theorem no_tip_call {i₀ : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Control.Follows i₀ z) (new : z.kind = .member)
    (m : i₀.center.2.kind = .member) (h₀ : supportsAt (Control.cells i₀) j)
    (deep : delta < (i₀.center.2.depth j).val)
    (off : i₀.center.2.decaying = false)
    (age : ¬((Control.cells i₀).center.doomed = true ∧
      s.U - 2*s.Q < (Control.cells i₀).center.age.val)) :
    z.death.dying = false := by
  have no : ¬Control.charged i₀ := by
    rintro (p|⟨_,p⟩|⟨k,left,_,g⟩|⟨p,_⟩|e|⟨⟨_,e⟩,_⟩|timeout)
    · exact p.1 m
    · have z₀ : i₀.center.2.kind = .germ := p.1.1
      exact Kind.noConfusion (m.symm.trans z₀)
    · have eq : (!k) = j := by
        by_contra r
        have e : k = j := by cases k <;> cases j <;> simp_all only [Bool.not_false,
          Bool.not_true,not_true_eq_false]
        exact left (e ▸ h₀)
      rw [eq] at g
      exact g.elim deep.not_ge (fun q => q.elim (fun m₀ => m₀ m) age)
    · exact Bool.noConfusion (off.symm.trans p)
    · exact member_priority m e
    · exact Kind.noConfusion (m.symm.trans e)
    exact (timeout.1.2.1 m).elim
  have a : Control.timerOut i₀ = some (fresh p₁) := ite_eq_right no
  have z₀ := (h.survivor (by simp [m,Kind.live]) (by simp [new,Kind.live])).1
  rw [a] at z₀
  rw [←Option.some.inj z₀]
  rfl

/-- Precisely the output used at the tip, with observable old-letter
conditions. A cut on a surviving member is harmless for this reset. -/
def resetsTip (f : Gap15.Fields A) :=
  ∀ w x z, Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) z →
    (A.F z).kind = .member → (A.F (w x)).kind = .member →
    ∀ j, supportsAt (basis (view A.M.L A.F A.M.B w x)) j →
    delta < ((A.F (w x)).depth j).val → (f.repair (w x)).decaying = false →
    ¬((A.F (w x)).doomed = true ∧ s.U - 2*s.Q < (A.F (w x)).age.val) →
    (A.F z).dying.self = false

/-- The reset implication holds for every real layer, including the
normalized unit-spaced layer. -/
theorem actualReset {p : Frontier.Design} {r : ℝ} (k : Frontier.Stage p r) :
    resetsTip k.fields :=
  fun _ _ _ step live m _ support deep off age =>
    no_tip_call (k.physical _ _ _ step) live m support deep off age

end
end Gacs.Paper.Seventeen
