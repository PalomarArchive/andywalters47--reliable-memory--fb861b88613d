module

public import Gacs.Paper.Gap15.EarlierSlice

/-! G → F. Walk from an undamaged offset back to the disputed pitch in blocks of 32. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {o o' y z : ℤ} {r r' : Bool}
    {a b t u v : Time} {i k : ℕ}

/-- Consecutive displacements in the same direction add. -/
theorem ray_add (s : Level) (y : ℤ) (r : Bool) (i k : ℕ) :
    (ray s ((ray s y r).place i) r).place k = (ray s y r).place (i+k) := by
  simp only [ray, Nat.cast_add]
  ring

/-- A member 32 places further inward guarantees earlier presence
at the tested pitch over a full clean inspection. -/
theorem Slices.from_inward (h : Slices A o y r u b) (p : sliceBound A)
    (seen : belonging A o ((ray s y r).place 32) b) (d : u ≤ a)
    (room : a+11000000000*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ b ∧ belonging A o y t := by
  let c := b - 11000000000*s.high
  have l : a ≤ c := le_tsub_of_add_le_right room
  have e : c+11000000000*s.high = b := tsub_add_cancel_of_le (le_add_self.trans room)
  have charge := p (h (d.trans l) (tsub_le_self : c ≤ b) le_rfl e.ge) (le_refl 32) seen
  obtain ⟨t,f,g,z⟩ := member_date (i:=11000000000) charge (by decide) (by simpa using e.le)
  exact ⟨t,l.trans_lt f,g.trans e.le,z⟩

/-- Each step costs at most 11 billion upper dwell times. This
is applied before the unique island, where the full strip is clear. -/
theorem step_out {n : ℕ} (p : sliceBound A) (d : u ≤ a)
    (clear : ∀ i < n, Slices A o ((ray s y r).place (32*i)) r u b)
    (seen : belonging A o ((ray s y r).place (32*n)) b)
    (room : a+(n:Time)*(11000000000*s.high) ≤ b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ belonging A o y t := by
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using room,le_rfl,by simpa [ray] using seen⟩
  | succ n ih =>
    have step : Slices A o ((ray s y r).place (32*n)) r u b := clear n (by omega)
    rw [Nat.mul_succ,← ray_add] at seen
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at room
    obtain ⟨v,l,t,x⟩ := step.from_inward p seen (d.trans le_self_add) room
    obtain ⟨w,g,f,m⟩ := ih (fun i hi => Slices.prefix (clear i (by omega)) t) x l.le
    exact ⟨w,g,f.trans t,m⟩

end
end Gacs.Paper.Seventeen.Locus
