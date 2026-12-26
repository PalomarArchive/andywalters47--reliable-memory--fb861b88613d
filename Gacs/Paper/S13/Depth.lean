module

public import Gacs.Paper.S13.Domain

/-! D13.8, true depth as a maximum inside one
colony. The measured field Depth is treated separately.
The row starts at one endpoint, with direction j. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {j : Bool} {c : ℕ → Cell s}

def joins (c : ℕ → Cell s) (j : Bool) (i : ℕ) :=
  index (c (i+1)).toHead = index (c i).toHead + sign j

def siblingsIn (c : ℕ → Cell s) (j : Bool) (i : ℕ) :=
  siblings (c i) (c (i+1)) j ∧ joins c j i

def agreesIn {α : Type} (c : ℕ → Cell s) (j : Bool) (F : ℕ → α) (i : ℕ) :=
  (c i).kind ≠ .vac ∧ (c (i+1)).kind ≠ .vac ∧ joins c j i ∧ F i = F (i+1)

/-- At an existing sibling, the extra depth restriction
requires the absence of a colony boundary. -/
theorem deep_edge {i : ℕ} (a : siblings (c i) (c (i+1)) j) :
    siblingsIn c j i ↔ ¬ endCell j (c i).toHead := by
  simp only [siblingsIn,a,true_and,joins,same_colony a]

def span (r : ℕ → Prop) (i k : ℕ) := ∀ m, m < k → r (i+m)

def lengthFrom (r : ℕ → Prop) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => if r i then lengthFrom r (i+1) n + 1 else 1

variable {r : ℕ → Prop} {i k n : ℕ}

/-- A row with k+1 successive open links has a first
link and k further ones. -/
theorem span_next : span r i (k+1) ↔ r i ∧ span r (i+1) k := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro m a
    rw [show i+1+m = i+(m+1) by omega]
    exact h _ (by omega)
  · rintro ⟨a,b⟩ (_|m) l
    · exact a
    · rw [show i+m.succ = i+1+m by omega]
      exact b _ (by omega)

/-- The computed length exceeds k exactly when
k links were available and the search budget allowed
at least that many. -/
theorem length_iff : k < lengthFrom r i n ↔ k ≤ n ∧ span r i k := by
  induction n generalizing i k with
  | zero =>
    cases k <;> simp [lengthFrom,span]
  | succ n ih =>
    cases k with
    | zero => rw [lengthFrom]; split <;> simp [span]
    | succ k => rw [lengthFrom,span_next]; split <;> simp_all

/-- A span inside one colony has raw displacement
k in the indicated direction at the level of residues,
even across a work-period cut. -/
theorem span_pos (links : ∀ u, r u → joins c j u) (a : span r i k) :
    index (c (i+k)).toHead = index (c i).toHead + (k:ℤ)*sign j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l := links (i+k) (a k (by omega))
    unfold joins at l
    rw [Nat.add_succ,l,ih (fun m b => a _ (by omega))]
    push_cast
    ring

/-- No such span can use Q links because both endpoint
residues are in a single Q-cell range. -/
theorem span_limit (links : ∀ u, r u → joins c j u) (a : span r i k) :
    k < s.Q := by
  obtain ⟨l,m⟩ := (located 0 (c i).toHead).1
  obtain ⟨u,v⟩ := (located 0 (c (i+k)).toHead).1
  have p := span_pos links a
  cases j <;> simp [sign] at p <;> omega

/-- With the physical budget Q, the true count is the
exact maximum in D13.8 for any such link predicate. -/
theorem depth_spec (links : ∀ u, r u → joins c j u) :
    k < lengthFrom r i s.Q ↔ span r i k :=
  length_iff.trans ⟨And.right,fun e => ⟨(span_limit links e).le,e⟩⟩

/-- A true depth of one detects precisely a missing
link, either by inconsistency or by crossing a boundary. -/
theorem shallow (links : ∀ u, r u → joins c j u) :
    lengthFrom r i s.Q = 1 ↔ ¬ r i := by
  have z : 0 < lengthFrom r i s.Q := (depth_spec links).mpr (by simp [span])
  have h : 1 < lengthFrom r i s.Q ↔ r i := by
    rw [depth_spec links,span_next]; simp [span]
  rw [← h]
  omega

end
end Gacs.Paper.Thirteen
