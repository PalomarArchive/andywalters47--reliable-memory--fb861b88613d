module

public import Chan.Onward

/-! **The arm marches.** Induction over the pitches. The two inputs are local: `land` (the far side is calm once pitch m sends)
and `heir` (a new growth cell beside a sender is a sender itself after c periods). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o : ℤ} {a b t : Time} {k : Bool} {c N : ℕ}

/-- Pitch m of the arm from o toward k. -/
def pitchAt (M : Rob S D) (o : ℤ) (k : Bool) (m : ℕ) : ℤ := if k then o+m*M.B else o-m*M.B

theorem pitch_giver (m : ℕ) : giver M (pitchAt M o k (m+1)) k = pitchAt M o k m := by
  cases k <;> simp [giver,pitchAt,Ten.shift] <;> ring

/-- Pitch m is a steady growth sender from b on. -/
def sends (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (m : ℕ) (b t : Time) : Prop :=
  ∀ q, b ≤ q → q ≤ t → Ready (z.cell (h (pitchAt M o k m) q)) k

/-- The time of one pitch. -/
def pace (M : Rob S D) (c : ℕ) : Time := ((3*growDelay+1440+c:ℕ):Time)*M.P.upper

end
end Gacs.Paper.SteadyBirth.Chan
