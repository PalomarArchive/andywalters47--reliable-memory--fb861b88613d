module

public import Gacs.Paper.S15.Residues

/-! D15.4 and the literal stopping alternative
in L15.5. Algorithm 14.4 (p.130) maps a vacant
site with vacant neighbors to a latent one.
It does not produce a live germ at the same
date. The latter change is described on p.134. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event}

def purgeTime := (delta+1:Time)*tau p₀ A.M.P.upper

def traceable (i : Event) :=
  ∀ t : Time, i.t < t+4*purgeTime A → t ≤ i.t → ¬Ten.affects A.M.L A.M.B A.h i.x t false

def ruleBirth (i : Event) :=
  ∃ z, leftValue A.h i.x i.t z ∧ (A.F z).kind = .vac ∧
  ∃ u : Ten.Input (Actor s), u.center = A.F z ∧ isolated u ∧
    (atCell A i).kind = birthKind u

def stop155 (start : Time) (i : Event) := i.t = start ∨ ruleBirth A i

def oldLive (i : Event) :=
  ∃ z, leftValue A.h i.x i.t z ∧ (A.F z).kind.live

/-- Each link starts at a live point or
one which was live immediately before this date.
Only a former sibling can require the latter. -/
theorem origin (e : link A p q) : (atCell A p).kind.live ∨ oldLive A p := by
  rcases e with h|(h|h)|h
  · exact Or.inl h.2.2.1
  · rcases h.2.2.1 with k|⟨i,j,l,_,g⟩
    · exact Or.inl k.1
    exact Or.inr ⟨_,l,g.1⟩
  · rcases h.2.2.1 with k|⟨i,j,_,l,g⟩
    · exact Or.inl k.2.1
    rw [h.1] at l
    exact Or.inr ⟨_,l,g.2.1⟩
  exact Or.inl (parent_link A p q h).2.2.1

/-- A birth in the literal sense of 14.4
has neither a live current value nor a live
old value. This conclusion uses only the local
guard and update, irrespective of the read date. -/
theorem birth_dead (h : ruleBirth A p) :
    ¬ (atCell A p).kind.live ∧ ¬ oldLive A p := by
  obtain ⟨z,l,g,u,e,k,d⟩ := h
  have v : u.center.kind = .vac := e.symm ▸ g
  rw [(newborn u v).1.mpr (Or.inl k)] at d
  constructor
  · exact fun a => a.2 d
  rintro ⟨i,j,m⟩
  rw [left_unique j l] at m
  exact m.1 g

/-- A path read backward from a live point
cannot end at an Algorithm 14.4 birth. This
includes a path with no links. -/
theorem no_birth_end (h : path A p ps q) (k : (atCell A q).kind.live) :
    ¬ ruleBirth A p := by
  intro b
  cases h with
  | nil => exact (birth_dead A b).1 k
  | step e _ => exact (origin A e).elim (birth_dead A b).1 (birth_dead A b).2

/-- With the literal named stopping rule,
a skirting path to a live point must start at
the bottom time of the indicated island. -/
theorem printed_end {u : Time} (h : path A p ps q) (k : (atCell A q).kind.live)
    (e : stop155 A u p) : p.t = u := e.resolve_right (no_birth_end A h k)

end
end Gacs.Paper.Fifteen
