module

public import Gacs.Paper.S13.March

/-! D13.10–13.13. Exposure refers to the absence of
siblings, as distinct from the within-colony counter
(#4062). A germ points outwards on the side away from
the center, using the strict side convention. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

inductive Motion
  | march | heal | finish | other
  deriving DecidableEq

def motion (x y : Cell s) (m : Motion) :=
  x.kind.live → y.kind.live →
    (x.addr ≠ y.addr → m = .finish) ∧
    (x.age ≠ y.age → (m = .heal ∧ x.frozen.val ≠ 0) ∨
      ((m = .march ∨ m = .finish) ∧ x.frozen.val = 0))

/-- March obeys the age and address restrictions
of Condition 13.10. -/
theorem march_changes (u : Ten.Input (Cell s)) (w : Counter p₁) :
    motion u.center (march u w).1 .march := by
  intro _ _
  by_cases h : (march u w).1 = u.center
  · simp [h]
  have e := ((moves u w).mp h).2
  refine ⟨?_,fun _ => Or.inr ⟨Or.inl rfl,e.1⟩⟩
  simp [march,plus]; split <;> rfl

def outward (x : Cell s) (j : Bool) :=
  if j then center s < x.addr.val else x.addr.val < center s

def legitimate (x : Cell s) (j : Bool) :=
  (x.kind = .member ∧ endCell j x.toHead) ∨
  (x.kind.extension j ∧ expanding x.toHead) ∨
  ((∃ i, x.kind = .growth i) ∧ s.stop < x.age.val ∧ endCell j x.toHead) ∨
  (x.kind = .germ ∧ outward x j ∧ (x.age.val < s.stop ∨ x.addr.val = germEnd s j))

def paired (u : Ten.Input (Cell s)) (j : Bool) :=
  u.adjacent j ∧ siblings u.center (u.side j) j

def protectedEdge (u : Ten.Input (Cell s)) (j : Bool) :=
  u.center.kind.live ∧ ¬paired u j ∧ legitimate u.center j

def exposed (u : Ten.Input (Cell s)) (j : Bool) :=
  u.center.kind.live ∧ ¬paired u j ∧ ¬legitimate u.center j

/-- Each live edge is either protected or exposed.
The alternatives are mutually exclusive. -/
theorem edge_cases (u : Ten.Input (Cell s)) (j : Bool)
    (p : u.center.kind.live) (l : ¬paired u j) :
    (protectedEdge u j ∨ exposed u j) ∧ ¬(protectedEdge u j ∧ exposed u j) := by
  simp only [protectedEdge,exposed,p,l,true_and]
  tauto

/-- Without a sibling a member is exposed exactly
away from its own colony end in that direction. -/
theorem member_exposed (u : Ten.Input (Cell s)) (j : Bool)
    (m : u.center.kind = .member) :
    exposed u j ↔ ¬paired u j ∧ ¬endCell j u.center.toHead := by
  simp [exposed,legitimate,m,Kind.live,Kind.extension]

/-- At a non-end position a protected nongerm must
be extending outwards. -/
theorem extension_here {x : Cell s} {j : Bool} (p : legitimate x j)
    (e : ¬endCell j x.toHead) (k : x.kind ≠ .germ) :
    x.kind.extension j ∧ expanding x.toHead := by
  simpa [legitimate,e,k] using p

def joinPieces (x y : Cell s) (j : Bool) :=
  endCell j x.toHead ∧ endCell (!j) y.toHead ∧
    legitimate x j ∧ legitimate y (!j)

def multiDomain (c : ℕ → Cell s) (n : ℕ) :=
  (∀ i < n, (c i).kind.live) ∧
  ∀ i, i+1 < n → siblings (c i) (c (i+1)) true ∨ joinPieces (c i) (c (i+1)) true

/-- Every domain is a multi-domain. -/
theorem multi_of_domain {c : ℕ → Cell s} {n : ℕ} (a : domain true c n) :
    multiDomain c n :=
  ⟨a.1,fun i b => Or.inl (a.2 i b)⟩

end
end Gacs.Paper.Thirteen
