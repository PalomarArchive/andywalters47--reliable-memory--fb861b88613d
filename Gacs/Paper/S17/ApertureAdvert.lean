module

public import Gacs.Paper.S17.ApertureUnreached

/-! §17.2. Read an opposing Member wish through its actual input date before testing its direction. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
open Control

/-- A surviving letter showing a Member wish to the left
must previously have been a real right-hand donor in range.
No preservation of its current donor qualifications is assumed. -/
theorem previous_donor {s : Level} {input : Ten.Input (Control.S s)} {z : Control.D s}
    (rule : Follows input z) (occ : z.kind ≠ .vac)
    (showing : z.repair.wish false = .member) :
    canGive input.center.2.repair true := by
  obtain ⟨x,rfl⟩ := rule.on occ
  rw [put_repair] at showing
  simp only [D.repair,D.actor,Control.assembled] at showing
  by_cases c : wishStep input false = Kind.member
  · exact ((wish_member input false).mp c).1.2
  simp [c] at showing

/-- The recorded donor read costs up to two upper dwells.
A visible Member wish cannot be justified by an untested
old preparatory state. -/
theorem earlier_donor (seen : seenLetter j.M.L (j.h x t)) (survey : viewed j.A x t)
    (late : j.s.high ≤ t) (offer : (j.portal.repair (j.h x t)).wish false = .member) :
    ∃ u, u < t ∧ t < u+2*j.s.high ∧ member j.A x u ∧
      (j.A.F (j.h x u)).addr.val ≤ center j.s + (delta:ℤ) := by
  have live : (j.A.F (j.h x t)).kind.live := (p.observed j.n _).mp seen
  obtain ⟨u,before,lag,read⟩ := recent_input j.ground survey live late
  have past := previous_donor (j.physical (atTime j.h u) x _ read) live.1 offer
  exact ⟨u,before,lag,past.1,right_limit past⟩
end Stage

end
end Gacs.Paper.Frontier
