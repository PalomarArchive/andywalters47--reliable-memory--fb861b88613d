module

public import Gacs.Paper.S17.Relay

/-! Lemma 17.2 → §20.2. Follow either physical rim through
the full gap length. The stopping time is independent of
the order of animation and includes both lost-end cases. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {z : Issuer s A.M} {p : Portal s A.M} {f : Gap15.Fields A} {r : Rims s}

namespace Crossing
variable (c : Crossing A z p x r a t) (g : Fills A z p)
    (w : WritesFace p) (P : Protocol f)
include c g w P

/-- Every selected donor has arrived by its turn. The
induction must make progress even if the other side created
the next donor before this service interval. -/
theorem sweeps (i : ℕ) (h : i ≤ r.length) : workingAt A x r a i := by
  induction i with
  | zero =>
    exact ⟨a,le_rfl,le_self_add,c.outside _ r.donor.1 r.donor.2.1⟩
  | succ i ih =>
    by_cases y : missingAt A x r a i
    · have d := c.shoulder g i h (ih (Nat.le_of_succ_le h)) y
      rw [←r.neighbor A x h] at d
      obtain ⟨b,l,k,m⟩ := turn (j := r.rightward) (x := r.point A x (i+1))
        (a := preparedAt A a i) P g w (fun _ => ⟨c.test i h,d,c.rival i h y⟩)
      exact ⟨b,le_self_add.trans (le_self_add.trans l),
        k.trans (le_self_add.trans_eq (advance_clock A a i).symm),m⟩
    unfold missingAt gap at y
    push Not at y
    obtain ⟨b,l,k,m⟩ := y
    exact ⟨b,le_self_add.trans l,k,m⟩

/-- All members are present with their actual addresses at
the common end of the sweep. This does not yet assert any
sibling link or agreement of the arm ages. -/
theorem placed {b : Time} (l : rounds A a r.length ≤ b) (k : b ≤ t)
    (i : ℕ) (u : i < s.Q) :
    member A (baseAt A x i) b ∧ (A.F (A.h (baseAt A x i) b)).addr.val = i := by
  have y : ∃ v, a ≤ v ∧ v ≤ b ∧ member A (baseAt A x i) v := by
    by_cases q : i < r.L ∨ r.R ≤ i
    · exact ⟨a,le_rfl,le_self_add.trans l,c.outside _ u q⟩
    obtain ⟨n,n₀,n₁⟩ := r.covers (i := i) (by omega) (by omega)
    obtain ⟨v,v₀,v₁,g₀⟩ := c.sweeps g w P (n+1) n₀
    unfold Rims.point at g₀
    rw [n₁] at g₀
    exact ⟨v,v₀,v₁.trans ((earlier A a n₀).trans l),g₀⟩
  obtain ⟨v,v₀,v₁,e⟩ := y
  have m := c.steady.stays i u v v₀ (v₁.trans k) e b v₁ k
  exact ⟨m,c.steady.aligned i u b (v₀.trans v₁) k m⟩
end Crossing

end
end Gacs.Paper.Seventeen

