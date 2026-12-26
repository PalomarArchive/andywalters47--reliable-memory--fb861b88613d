module

public import Gacs.Paper.S17.WarmSeam

/-! §17.2. Pass from the integer edge log to a warm interval on the actual trajectory. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

/-- A broken pair of physical beams with the full 21-link
calendar and the observation margin. No joining conclusion
appears among these premises. -/
def warmConflict (A : Scene s S D) (x : ℤ) (b : Time) (i : ℕ) :=
  ∃ (l H L : ℕ), (l:Time)=b ∧
    brokenEdge (fun n => row A x (l+n:ℕ)) A.M A.h l H L (170*H) i

/-- Discrete histories are constant to the right of each
integer row, through the last fractional part of each dwell. -/
theorem warmConflict.closes {i : ℕ} (q : warmConflict A x b i)
    (dg : discrete A.h)
    (lo : b+168*A.M.P.upper ≤ t) (hi : t ≤ b+170*A.M.P.upper) :
    joint A x t i := by
  obtain ⟨l,H,L,eq,e⟩ := q
  have period : A.M.P.upper=H := by
    obtain ⟨_,_,p,_⟩ := e
    exact p.period
  have lo' : l+168*H ≤ ⌊t⌋₊ := by
    rw [Nat.le_floor_iff zero_le]
    push_cast
    rwa [eq,←period]
  have hi' : ⌊t⌋₊ ≤ l+170*H := by
    apply Nat.cast_le (α:=Time) |>.mp
    push_cast
    rw [eq,←period]
    exact (Nat.floor_le zero_le).trans hi
  have meet := seam_dates (m:=⌊t⌋₊-l) e (by omega) (by omega)
  have cut : l+(⌊t⌋₊-l) = ⌊t⌋₊ := by omega
  rw [cut] at meet
  change siblings (A.F (A.h (baseAt A x i) t)).toCell
    (A.F (A.h (baseAt A x (i+1)) t)).toCell true
  rw [dg _ t,dg _ t]
  exact meet

end
end Gacs.Paper.Seventeen
