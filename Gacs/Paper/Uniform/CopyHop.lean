module

public import Gacs.Paper.Uniform.CopyPath

/-! §§18.1–5 → 19.8. Time the *actual ordered slices* of a
single protected copy. Unlike a single equal-width train,
several slices can originate or stop at the same address.
The local two-dwell handoff and final receive latch remain
explicit obligations of the physical mail rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve
noncomputable section

structure Envelope (α : Type) where
  fromAddr : ℕ
  toAddr : ℕ
  info : α

/-- Addresses and slice indices use the orientation of Path.
The old and final data fields are indexed by column, then
slice. A blank sent on the physical track is none. -/
structure Log (α : Type) where
  start : Time
  finish : Time
  old : ℕ → ℕ → α
  last : ℕ → ℕ → α
  mail : Time → ℕ → Option (Envelope α)

namespace Path
variable {s : Level} (r : Path s.Q) {α : Type} (l : Log α)

def letter (d : ℕ) : Envelope α :=
  ⟨r.src d,r.dst d,l.old (r.src d) (r.origin d)⟩

def has (d x : ℕ) (t : Time) : Prop :=
  ∃ u, l.start ≤ u ∧ u ≤ t ∧ l.mail u x = some (r.letter l d)

def hop (d x : ℕ) : Prop := d < r.n ∧ r.src d ≤ x ∧ x ≤ r.dst d

/-- A leading slice at the same receiver need only reach that
receiver. Otherwise it must have advanced to the next cell. -/
def ahead (d x : ℕ) := min (x+1) (r.dst (d-1))

/-- Local condition to prove on a protected Post/Move trace.
At the source the current slice is available by construction.
Elsewhere the previous site has seen it. The slice ahead has
cleared this site, or has itself arrived at its destination. -/
def service : Prop :=
  ∀ d x t, r.hop d x → l.start ≤ t → t + 2*s.high ≤ l.finish →
    (r.src d < x → r.has l d (x-1) t) →
    (0 < d → r.has l (d-1) (r.ahead d x) t) →
    r.has l d x (t + 2*s.high)

/-- An independent Receive-mail condition. A delivered message
has been latched at the correct address by the read, without
subsequent corruption of that slice. -/
def latch : Prop :=
  ∀ d < r.n, ∀ t, t + 2*s.high ≤ l.finish → r.has l d (r.dst d) t →
    l.last (r.dst d) ((r.src d-r.a)%r.T) = (r.letter l d).info

def rank (d x : ℕ) := x - r.src d + 2*d
def due (s : Level) (l : Log α) (k : ℕ) := l.start + 2*s.high*k

private theorem mono {a b : ℕ} (h : a ≤ b) : due s l a ≤ due s l b := by
  unfold due
  gcongr

private theorem later {d x : ℕ} {t u : Time} (h : t ≤ u) (k : r.has l d x t) :
    r.has l d x u := by
  obtain ⟨v,a,b,e⟩ := k
  exact ⟨v,a,b.trans h,e⟩

private theorem unblock {d x : ℕ} (k : r.hop d x) (h : 0 < d) :
    r.hop (d-1) (r.ahead d x) ∧ r.rank (d-1) (r.ahead d x) < r.rank d x := by
  obtain ⟨a,b,c⟩ := k
  have p := r.neighbor h a
  have e := (r.bounds (d := d-1) (by omega)).1
  unfold hop ahead rank
  omega

/-- Induction of §18.1, using x−src(d)+2d. An initial post
also consumes a step. Multiple slices on one source need the
ahead condition even before their first hop. -/
theorem arrival (move : r.service l) (d x : ℕ) (k : r.hop d x)
    (b : due s l (r.rank d x+1) ≤ l.finish) :
    r.has l d x (due s l (r.rank d x+1)) := by
  have e : due s l (r.rank d x+1) = due s l (r.rank d x)+2*s.high := by
    unfold due
    push_cast
    ring
  rw [e] at b ⊢
  have v : due s l (r.rank d x) ≤ l.finish :=
    (le_add_of_nonneg_right zero_le).trans b
  apply move _ _ _ k (le_add_of_nonneg_right zero_le) b
  · intro p
    have m : r.hop d (x-1) := by unfold hop at *; omega
    have n : r.rank d (x-1) < r.rank d x := by unfold rank; omega
    have u := mono (s := s) l n
    exact later _ _ u (arrival move _ _ m (u.trans v))
  intro p
  obtain ⟨m,n⟩ := r.unblock k p
  have u := mono (s := s) l n
  exact later _ _ u (arrival move _ _ m (u.trans v))
termination_by r.rank d x
decreasing_by all_goals assumption

end Path
end
end Gacs.Paper.Uniform.Fabric
