module

public import Gacs.Paper.Frontier.ReachFace

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

/-- A facing body at a positive distance strictly below two pitches
already touches the target or could not be separated from the issuer. -/
theorem emptyFront {i : Bool} (aim :
    if i then z+j.M.B ≤ y ∧ y < z+2*(j.M.B:ℤ)
         else y+j.M.B ≤ z ∧ z < y+2*(j.M.B:ℤ))
    (m : j.present z t)
    (away : ¬touches (shown p.orbit) j.w j.n y t)
    (side : Ten.nearSide j.M.B z i x) : ¬j.present x t := by
  intro h
  have legal : Gacs.Paper.separated j.M.L.vacancy j.M.B (atTime j.h t) := j.ground.regular.legal t
  have back := legal _ _ h m
  have up := legal _ _ m h
  apply away
  refine ⟨x,_,?_,j.display.mpr ⟨h,rfl⟩⟩
  change |x-y| < (j.M.B:ℤ)
  rw [abs_lt]
  cases i <;> simp [Ten.nearSide] at side aim <;> omega

theorem paidGuard (safe : SelfOrg.safe j.w j.n y 0 t (9*B p.plan.R j.n))
    (z : ℤ) (near : |z-y| ≤ 4*(j.M.B:ℤ)) :
    ∀ r ≤ t, Fourteen.guard j.M j.h z r true := by
  have pos : 0 < look p.plan j.n := by
    have := (scales_pos p.plan.large j.n).2.2
    unfold look
    positivity
  exact fun _ h => safe_guard (pos.trans_le le_add_self) zero_le h safe near

/-- A first colony occupies a previously empty physical column. -/
theorem opens (m : Trial p.base d) (w : Sample p.base) (start : w ∈ SelfOrg.starts m)
    (n : ℕ) (x : ℤ) :
    (p.cell (n+1) (p.history (n+1) w x 0)).2.kind = .vac := by
  have h : ¬(choices (p.reader n) (p.history n w) x ⌊(0:Time)⌋₊).Nonempty := by
    rintro ⟨z,v⟩
    obtain ⟨r,f⟩ := Finset.mem_filter.mp v
    have e : z = 0 := by simpa using r
    subst z
    have q := (f.2.2.2.2 0 (show 0 < (p.lev n).Q from by
      have := (stages (p.lev n)).1; omega)).2
    change (p.cell n (p.history n w (Nineteen.place (p.lev n) x 0) ↑(0:ℕ))).2.kind = .member at q
    rw [Nat.cast_zero] at q
    rcases Stage.at_zero m w start n (Nineteen.place (p.lev n) x 0) with t|t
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

end Reach

end
end Gacs.Paper.Frontier
