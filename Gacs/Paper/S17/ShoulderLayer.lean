module

public import Gacs.Paper.S17.ShoulderLife

/-! §14.22 → §17.2. Erode one spatial pitch at each strict decrease of the old Healing ceiling. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Number of complete pitches guaranteed to either side of k. -/
def recessed (s : Level) (n k : ℕ) := n ≤ k ∧ k+n < s.Q

namespace Solid
variable (h : j.Solid x a b)
include h

/-- On the band inset one more pitch both real ports see loads
bounded by the preceding band. No rule for an outside port is used. -/
theorem bound_ports {n z : ℕ} (inside : recessed j.s (n+1) k)
    (i : t ∈ Set.Icc a b)
    (level : ∀ l, recessed j.s n l →
      (j.fields.repair (j.h (Nineteen.place j.s x l) t)).healing.val ≤ z) (r : Bool) :
    ((readAt j.fields (Nineteen.place j.s x k) t).side r).healing.val ≤ z := by
  unfold recessed at inside
  obtain ⟨l,w,loc⟩ : ∃ l, recessed j.s n l ∧
      near j.A (Nineteen.place j.s x k) r = Nineteen.place j.s x l := by
    cases r
    · cases k with
      | zero => omega
      | succ k => exact ⟨k,by unfold recessed; omega,(j.pitch_next x k).2⟩
    exact ⟨k+1,by unfold recessed; omega,(j.pitch_next x k).1⟩
  have other : member j.A (near j.A (Nineteen.place j.s x k) r) t := by
    rw [loc]
    exact (h.run (k:=l) (by unfold recessed at w; omega)).live t i
  rw [(h.port (by omega) i other).2,loc]
  exact level l w

/-- Every block of q+2 upper dwells reduces the Healing ceiling
by one on a band inset one farther from arbitrary outside letters. -/
theorem layers (n : ℕ) (l : n ≤ healSpan) (on : recessed j.s n k)
    (start : a+(n:Time)*tau (Control.releaseDelay+1) j.s.high ≤ t) (end₁ : t ≤ b) :
    (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val ≤ healSpan-n := by
  induction n generalizing k t with
  | zero => exact Nat.le_of_lt_succ (j.fields.repair _).healing.isLt
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at start
    have ok : k < j.s.Q := by unfold recessed at on; omega
    have life := (h.run ok).slice le_self_add (le_self_add.trans start) end₁
    have low := below_ceiling life j.clearClock (healSpan-n) (by decide) (by omega)
      (fun _ i => h.covered ok ⟨le_self_add.trans i.1,i.2.trans end₁⟩)
      (fun _ i r _ => h.bound_ports on ⟨le_self_add.trans i.1,i.2.trans end₁⟩
        (fun _ u => ih (by omega) u i.1 (i.2.trans end₁)) r) start
    change (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val < healSpan-n at low
    omega
end Solid
end Stage

end
end Gacs.Paper.Frontier
