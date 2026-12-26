module

public import Gacs.Paper.Frontier.Count

/-! G → §21.3. The homogeneous start has no old remnant. Every occupied site begins with fresh activation timers, even at a decoded level. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}


/-- At time zero the physical row consists of the actual idle
letters. No higher candidate can be made out of that row, or
out of the resulting vacant upper rows. -/
theorem at_zero (m : Trial p.base d) (w : Sample p.base) (start : w ∈ SelfOrg.starts m)
    (n : ℕ) (x : ℤ) :
    (p.cell n (p.history n w x 0)).2.kind = .vac ∨
      Control.firstRead (p.cell n (p.history n w x 0)).2 := by
  induction n generalizing x with
  | zero =>
    right
    change w 0 = fun _ => p.base.init m.msg at start
    have k : p.history 0 w x 0 = (w 0 x,false) := by
      change Ten.rows p.base.tr w ⌊(0:Time)⌋₊ x = _
      rw [Nat.floor_zero]
      rfl
    rw [k,start]
    change Control.firstRead (unpack p.low p.cells (p.seed m.msg)).2
    rw [unpack,Chip.seed,Seven.det_attach,round_trip]
    exact ⟨rfl,rfl,fun _ _ => (by decide : (loaded Gap15.growDelay).val ≠ 1)⟩
  | succ n ih =>
    left
    have h : ¬(choices (p.reader n) (p.history n w) x ⌊(0:Time)⌋₊).Nonempty := by
      rintro ⟨z,v⟩
      obtain ⟨r,f⟩ := Finset.mem_filter.mp v
      have e : z = 0 := by simpa using r
      subst z
      have q := (f.2.2.2.2 0 (show 0 < (p.lev n).Q from by
        have := (stages (p.lev n)).1; omega)).2
      change (p.cell n (p.history n w (Nineteen.place (p.lev n) x 0) ↑(0:ℕ))).2.kind = .member at q
      rw [Nat.cast_zero] at q
      rcases ih (Nineteen.place (p.lev n) x 0) with t|t
      · exact Kind.noConfusion (t.symm.trans q)
      exact Kind.noConfusion (t.1.symm.trans q)
    change (p.cell (n+1) (decoded (p.reader n) (p.history n w) x 0)).2.kind = .vac
    unfold Nineteen.decoded filterConflicts
    split
    · rfl
    unfold atTime Nineteen.proposal
    split
    · rfl
    split
    · exact (h (by assumption)).elim
    rfl

theorem dormant_zero {x : ℤ} (k : j.present x 0) : Control.firstRead (j.data x 0) :=
  (at_zero j.trial j.w j.start j.n x).resolve_left ((p.present j.n _).mp k)

end Stage
end
end Gacs.Paper.Frontier
