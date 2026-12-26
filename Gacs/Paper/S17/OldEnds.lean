module

public import Gacs.Paper.S17.Recovered

/-! 17.2 → Window.repaired. Read the actual older edge histories to carry the old pieces to the observation date. Only a singleton has no such history. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

abbrev site (i : ℕ) := Seventeen.baseAt z.j.A z.e.left i
abbrev here (i : ℕ) (u : Time) := Seventeen.member z.j.A (z.site i) u
abbrev idAt (i : ℕ) (u : Time) := (Seventeen.row z.j.A z.e.left u i).addr.val
abbrev begins (i : ℕ) (u : Time) := Entrance z.j.A (z.site i) z.a u
abbrev survivesAt (i : ℕ) := i < z.r.L ∨ z.r.R ≤ i
abbrev terminalSite (i : ℕ) := i = 0 ∨ i+1 = z.j.s.Q

/-- A one-member old remnant has no neighboring old edge.
Only in this case do the existing writer observations leave
a separate survival condition. -/
def singleLife :=
  ∀ i, (i = 0 ∧ z.r.L = 1) ∨ (i+1 = z.j.s.Q ∧ z.r.R = i) →
    ∀ v, z.a ≤ v → v ≤ z.readyBy → z.here i v

/-- Read only the first member at either end. A later grant
there is checked only if that end was initially missing. -/
def firstAddress :=
  ∀ i, i < z.j.s.Q → z.terminalSite i → ∀ u, u ≤ z.readyBy →
    ((u = z.a ∧ z.here i u) ∨ z.begins i u) → z.idAt i u = i

variable {i : ℕ} {u v : Time}

/-- All old addresses except a lone surviving endpoint are
accounted for by an existing old edge on at least one side. -/
theorem standing (old : z.edgeRead) (one : z.singleLife)
    (iq : i < z.j.s.Q) (outside : z.survivesAt i)
    (l : z.a ≤ u) (e : u ≤ z.readyBy) : z.here i u := by
  rcases outside with h|h
  · cases i with
    | zero =>
      by_cases m : z.r.L = 1
      · exact one 0 (.inl ⟨rfl,m⟩) u l e
      have wide : 210 ≤ z.j.s.Q := (stages z.j.s).1
      exact (old 0 (by omega) (.inl (by omega)) u l (.inl e)).ends.this.1
    | succ i =>
      exact (old i iq (.inl h) u l (.inl e)).ends.that.1
  by_cases k : i+1 < z.j.s.Q
  · exact (old i k (.inr h) u l (.inl e)).ends.this.1
  by_cases r : z.r.R = i
  · exact one i (.inr ⟨by omega,r⟩) u l e
  cases i with
  | zero => omega
  | succ i =>
    exact (old i iq (.inr (by omega)) u l (.inl e)).ends.that.1

/-- The physical table forbids a retained original endpoint
from changing its actual address, even across Finish. -/
theorem end_fixed (reserve : Gap15.funded z.j.s)
    (old : z.edgeRead) (one : z.singleLife) (origin : z.firstAddress)
    (past : z.recoveryPast) (iq : i < z.j.s.Q) (outside : z.survivesAt i)
    (last : z.terminalSite i) (l : z.a ≤ u) (e : u ≤ z.readyBy) :
    z.idAt i u = i := by
  have q := (z.j.protocol reserve).table
  have checks := z.warm_column past iq
  have m {s : Time} (x : z.a ≤ s) (y : s ≤ z.readyBy) := z.standing old one iq outside x y
  have run : MemberRun z.j.A (z.site i) z.a u :=
    ⟨z.j.ground,l,fun _ h => m h.1 (h.2.trans e),
      fun _ h => checks.check (Or.inl rfl) h.1 (h.2.trans e)⟩
  have first := origin _ iq last _ (l.trans e)
    (.inl ⟨rfl,m le_rfl (l.trans e)⟩)
  have k : (Seventeen.row z.j.A z.e.left u i).kind = .member := m l e
  have legal := checks.legal z.j.ground q (Or.inl rfl) l e
    (by change (Seventeen.row z.j.A z.e.left u i).kind.live; rw [k]; trivial)
  have inside : innerAddr z.j.s (z.idAt i u) :=
    (inner_iff 0 _).mp ((Twelve.placed 0 _ legal).1 k)
  have h := run.fixed q
  change z.idAt i u % (z.j.s.Q:ℤ) = z.idAt i z.a % (z.j.s.Q:ℤ) at h
  rwa [Int.emod_eq_of_lt inside.1 inside.2,first,Int.emod_eq_of_lt (by omega) (by omega)] at h

/-- The internal addresses of an entire older piece are fixed by
its one end and the matched observations along the old edges. -/
theorem old_placed (reserve : Gap15.funded z.j.s)
    (old : z.edgeRead) (one : z.singleLife) (origin : z.firstAddress)
    (past : z.recoveryPast) (iq : i < z.j.s.Q) (outside : z.survivesAt i)
    (l : z.a ≤ u) (e : u ≤ z.readyBy) :
    z.idAt i u = i := by
  rcases outside with h|h
  · induction i with
    | zero =>
      exact z.end_fixed reserve old one origin past iq (.inl h) (.inl rfl) l e
    | succ i ih =>
      have pair : z.idAt (i+1) u = z.idAt i u + sign true :=
        (old i iq (.inl h) u l (.inl e)).ends.next
      rw [pair,ih (by omega) (by omega)]
      simp [sign]
  have up : i ≤ z.j.s.Q-1 := by omega
  induction up using Nat.decreasingInduction with
  | self =>
    exact z.end_fixed reserve old one origin past iq (.inr h) (.inr (by omega)) l e
  | of_succ i h₀ ih =>
    have pair : z.idAt (i+1) u = z.idAt i u + sign true :=
      (old i (by omega) (.inr h) u l (.inl e)).ends.next
    rw [ih (by omega) (by omega)] at pair
    simp only [sign,ite_true] at pair
    omega

end Window
end
end Gacs.Paper.Frontier
