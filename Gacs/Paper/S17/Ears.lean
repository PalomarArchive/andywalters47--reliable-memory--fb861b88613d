module

public import Gacs.Paper.S17.Rest
public import Gacs.Paper.S17.Deadline

/-! Lemma 17.2 → §20.2. Read the pair from an actual physical
history. The clock hypotheses concern local writing on each side
and the short initial lifts. They do not require persistent links. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {i : ℕ}

def logAt (A : Scene s S D) (x : ℤ) (w : S → Bool) (d : ℕ → Time) (i u : ℕ) :
    Marked s :=
  ⟨row A x (d u) i,w (A.h (baseAt A x i) (d u))⟩

/-- The two genuine neighbouring columns, from the contact
row to the deadline. Only age-changing writes require
a corresponding March, Finish or healing read. -/
def edgeLog (A : Scene s S D) (w : S → Bool) (x : ℤ) (b t : Time) (i : ℕ) :=
  ∃ (L n : ℕ) (d : ℕ → Time) (u v : ℕ → ℤ), d 0 = b ∧ d n = t ∧ Monotone d ∧
    Hearing (logAt A x w d i) (logAt A x w d (i+1)) u v true L n ∧
    |2*(v 0-u 0)| < s.U

/-- Glue persists on these actual columns from a genuine
sibling edge, including ordinary Finish cuts. -/
theorem edgeLog.kept {w : S → Bool} (g : edgeLog A w x b t i) (e : joint A x b i) :
    joint A x t i := by
  obtain ⟨L,n,d,u,v,v₀,v₁,_,q,m⟩ := g
  obtain ⟨f₀,f₁⟩ := q.left.lifted 0 (Nat.zero_le _)
  obtain ⟨a₀,a₁⟩ := abs_lt.mp m
  rw [←v₀] at e
  have y := joined_height (q.left.neighbors 0 (Nat.zero_le _)) f₀ f₁ a₀ a₁.le e
  rw [←v₁]
  exact preserved q.left q.right y le_rfl

/-- Separate the old outside links and grants from the one
pair whose two sites can have different ancestry. -/
structure Rivets (A : Scene s S D) (w : S → Bool) (x : ℤ) (r : Rims s)
    (a b t : Time) : Prop where
  old : ∀ i, i+1 < s.Q → i+1 < r.L ∨ r.R ≤ i → edgeLog A w x a t i
  issued : ∀ i, i+1 < s.Q → ∀ u, u ≤ b → (received A (baseAt A x i) a u true ∨
    received A (baseAt A x (i+1)) a u false) → edgeLog A w x u t i

/-- Outside of a possible seam between independent fronts,
the old edge or the donor edge really is present at the
requested date under the local writer conditions. -/
theorem Rivets.other {w : S → Bool} (g : Rivets A w x r a b t)
    (h : Remnant A x r a t) (l : i+1 < s.Q) (d : ¬seamAt A x r a b i) :
    joint A x t i := by
  by_cases c : i+1 < r.L ∨ r.R ≤ i
  · exact (g.old i l c).kept (h.initial i l c)
  have v : entryEdge A x a b i := by
    by_contra m
    exact d ⟨l,by omega,by omega,m⟩
  obtain ⟨u,e,q,m⟩ := v
  exact (g.issued i l u e q).kept m

end
end Gacs.Paper.Seventeen
