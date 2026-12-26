module

public import Gacs.Paper.S17.PairedLift

/-! §14.23 → §16.4. Every charged rephasing aims at the real neighboring member's height on both sides. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

open Gacs.Paper.Seventeen
variable {X Y : ℕ → Marked s} {D₀ : ℕ → Time} {m n k : ℕ}
    {α β : ℤ} {r : Bool} {H : Time}

/-- Extract the two positive jump tests from the exact rule.
The rear side uses equality and the direction of the request
does not affect the assertion. -/
theorem both_positive {v : Ten.Input (Marked s)} {d : Bool → Depth}
    (call : moves v d) (r : Bool) :
    0 < jump v.center.raise v.center.toCell (v.side r).toCell := by
  obtain ⟨j,_,_,_,_,_,back,front,_⟩ := call
  have e : r = j ∨ r = !j := by cases r <;> cases j <;> decide
  rcases e with rfl|rfl
  · exact front
  rw [back]
  decide

/-- Translate the actual adjustment command. The pair might
be separated at the read. Agreement of the sign is required
precisely at a close read. -/
theorem aimed {v : Ten.Input (Marked s)} {d : Bool → Depth}
    (a : Marked s) (b : Marked s) (here : v.center = a) (there : v.side r = b)
    (call : moves v d) (p : represents a.toCell α) (q : represents b.toCell β)
    (near : |β-α| ≤ 9) :
    (if a.raise then Seventeen.height a.toCell α < Seventeen.height b.toCell β
     else Seventeen.height b.toCell β < Seventeen.height a.toCell α) ∧
    (linked (Seventeen.height a.toCell α) (Seventeen.height b.toCell β) →
      a.raise = b.raise) := by
  have hu : 20 < s.U := by have := stages s; unfold Level.U; omega
  rw [abs_le] at near
  have e := jump_lift (k:=a.raise) p q (by omega) (by omega)
  have t := both_positive call r
  rw [here,there,e] at t
  unfold potential signed at t e
  constructor
  · split_ifs at t ⊢ <;> omega
  intro k
  have use : |jump v.center.raise v.center.toCell (v.side r).toCell| ≤ 1 := by
    rw [here,there,e,abs_le]
    unfold linked at k
    split <;> omega
  have sign := (checks call r use).1.2
  rwa [here,there,eq_comm] at sign

def direction (X : ℕ → Marked s) (i : ℕ) := (X i).raise

/-- On a marked write the unwrapped motion is signed and unit
against both neighbors. March and Finish require a thawed cell. -/
theorem rephase_order (p : represents (X 0).toCell α) (q : represents (Y 0).toCell β)
    (close : |unroll Y β i - unroll X α i| ≤ 9)
    (f : i ≤ k) (held : ∀ z, i ≤ z → z ≤ k → X z = X i)
    (same : (X (k+1)).addr = (X k).addr)
    (marked : hadMark X k) (cmd : Order X Y (unroll X α) r i k 2) :
    Swing (liftedLevel X α) (liftedLevel Y β) (direction X) (direction Y) i k := by
  have marked₀ : hadMark X i := by unfold hadMark at *; rwa [held k f le_rfl] at marked
  cases cmd with
  | advance _ _ _ _ _ _ _ clear => exact False.elim (clear i le_rfl le_self_add marked₀)
  | finish _ _ _ _ _ clear => exact False.elim (clear i le_rfl le_self_add marked₀)
  | sync m v ix iy call e =>
    have u := aimed (X i) (Y i) ix iy call (residue p i) (residue q i) close
    refine ⟨f,?_,?_,u.1,u.2⟩
    · intro j ij jk
      unfold liftedLevel levels direction
      rw [unroll_hold ij (fun r a b => held r a (b.trans jk)),held j ij jk]
      exact ⟨rfl,rfl⟩
    unfold liftedLevel levels Seventeen.height centerDist direction
    rw [e,unroll_hold f held,same]
    cases (X i).raise <;> simp [sign] <;> omega

end
end Gacs.Paper.Seventeen.Locus
