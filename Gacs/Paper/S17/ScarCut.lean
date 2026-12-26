module

public import Gacs.Paper.S17.ScarPulse

/-! §17.2. A rephasing move must pay for the thaw even when it steps across age zero. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Control
variable {u : Ten.Input (Control.S s)} {z : Control.D s}

/-- An ordinary unpinned step gains at most one age. The result
also covers a Finish that writes zero. -/
theorem unpinned_step (read : Control.Follows u z)
    (old : u.center.2.kind.live) (now : z.kind.live)
    (cold : u.center.2.core.val.frozen.val = 0) :
    z.core.val.age.val ≤ u.center.2.core.val.age.val+1 := by
  have eq := congrArg Head.age (read.head now.1)
  rcases (read.survivor old now).2 with ⟨_,g⟩|⟨_,_,g⟩
  · rw [g] at eq
    change z.core.val.age = ageOut u at eq
    change (cells u).center.frozen.val = 0 at cold
    rw [eq,ageOut,ite_eq_right (fun a => a.2 cold)]
    unfold movement marchStep
    dsimp only
    split
    · rename_i p
      rw [(plus_age p.2.2.1).1]
      exact le_rfl
    exact Nat.le_succ _
  rw [g] at eq
  change z.core.val.age = zeroAge s at eq
  rw [eq]
  exact Nat.zero_le _

end
end Gacs.Paper.Seventeen
