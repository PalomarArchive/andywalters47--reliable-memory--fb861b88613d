module

public import Gacs.Paper.Gap15.ClockFinishSpan

/-! G · §16.4 → §20.2. First entry into a condition that can change only on the integer jump grid. The left endpoint may be a clipped instant. Used for the first new pitch and the last old pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

def adjacentDates (u v : Time) :=
  u < v ∧ ∀ w ∈ Set.Ico u v, ⌊w⌋₊ = ⌊u⌋₊

theorem entry {P : Time → Prop} (early : ¬P b) (late : P t) (span : b ≤ t)
    (stable : ∀ u v, b ≤ u → u ≤ v → v ≤ t → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u) :
    ∃ u v, b ≤ u ∧ adjacentDates u v ∧ v ≤ t ∧ P v ∧ ∀ w ∈ Set.Ico b v, ¬P w := by
  let Q (n : ℕ) := b ≤ (n:Time) ∧ P n
  have clip (w : Time) (bw : b ≤ w) (wt : w ≤ t) (p : P w) : Q ⌊w⌋₊ := by
    have l : b ≤ (⌊w⌋₊:Time) := by
      by_contra! r
      have eq := le_antisymm (Nat.floor_mono bw) ((Nat.le_floor_iff zero_le).mpr r.le)
      exact early (stable _ _ le_rfl bw wt eq p)
    exact ⟨l,stable _ _ l (Nat.floor_le zero_le) wt (Nat.floor_natCast _) p⟩
  have q : ∃ n, Q n := ⟨_,clip t span le_rfl late⟩
  let n := Nat.find q
  obtain ⟨start,p⟩ := (Nat.find_spec q : Q n)
  have order : b < (n:Time) := start.lt_of_ne (fun eq => early (eq.symm ▸ p))
  have nz : 0 < n := by exact_mod_cast (zero_le.trans_lt order : (0:Time) < n)
  let u := max b (↑(n-1:ℕ):Time)
  have below : u < (n:Time) := max_lt order (Nat.cast_lt.mpr (by omega))
  refine ⟨u,n,le_max_left _ _,⟨below,?_⟩,(Nat.cast_le.mpr
    (Nat.find_min' q (clip t span le_rfl late))).trans (Nat.floor_le zero_le),p,?_⟩
  · intro w h
    have up : ⌊w⌋₊ < n := Nat.floor_lt zero_le |>.mpr h.2
    have dn : n-1 ≤ ⌊u⌋₊ := (Nat.le_floor_iff zero_le).mpr (le_max_right _ _)
    exact le_antisymm (by omega) (Nat.floor_mono h.1)
  intro w d p'
  exact Nat.find_min q (m := ⌊w⌋₊) (Nat.floor_lt zero_le |>.mpr d.2) (clip w d.1 (d.2.le.trans ((Nat.cast_le.mpr
    (Nat.find_min' q (clip t span le_rfl late))).trans (Nat.floor_le zero_le))) p')

theorem adjacentDates.held (dates : adjacentDates u v)
    (l : u ≤ w) (h : w < v) (x : ℤ) : j.h x w = j.h x u :=
  (j.gridline x w).trans ((congrArg (fun n : ℕ => j.h x ↑n)
    (dates.2 w ⟨l,h⟩)).trans (j.gridline x u).symm)

theorem adjacentDates.changed (dates : adjacentDates u v)
    (h : j.h x v ≠ j.h x u) : switch j.h x v := by
  obtain ⟨w,l,z,g⟩ := change_between j.ground.regular.right dates.1.le h
  rcases z.eq_or_lt with a|a
  · exact a ▸ g
  obtain ⟨n,rfl⟩ := switches_integer j.gridline g
  have e := dates.2 n ⟨l.le,a⟩
  rw [Nat.floor_natCast] at e
  exact False.elim (l.not_ge ((Nat.cast_le.mpr e.le).trans (Nat.floor_le zero_le)))

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
