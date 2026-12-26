module

public import Channel.Touch
public import Gacs.Paper.Amplifier.Travel
public import Gacs.Paper.Amplifier.Meeting

/-! §21.4 at the lower level. In a zone with control, each sample of a wrong color has an earlier one, at least one read
slice before and at most one contact window more. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal NNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {c R x : ℤ} {E a t : Time} {s : Strong.Word 1}

/-- A cell seen in another color than `s`. -/
def red (j : Stage p d) (s : Strong.Word 1) (y : ℤ) (t : Time) :=
  ∃ e, SelfOrg.see (shown p.orbit) j.n j.w y t = some e ∧ e.color ≠ s

/-- The control of a zone lasts. -/
theorem held (fill : replenish (shown p.orbit) j.w j.n) (z : unhurt j c R a E)
    (start : ∀ y, |y-c| + 9*j.M.B ≤ R → control (shown p.orbit) j.w j.n y a) (loc : |x-c| + 9*j.M.B ≤ R)
    (at' : a ≤ t) (tE : t ≤ E) : control (shown p.orbit) j.w j.n x t :=
  persistent j.w j.n p.orbit j.ok.1 fill at' (z.safe loc tE) (start x loc)

/-- **Each sample of a wrong color has an earlier one.** -/
theorem back (fill : replenish (shown p.orbit) j.w j.n) (go : move (shown p.orbit) j.w j.n) (z : unhurt j c R a E)
    (warm : j.M.P.upper ≤ a) (start : ∀ y, |y-c| + 9*j.M.B ≤ R → control (shown p.orbit) j.w j.n y a)
    (loc : |x-c| + 9*j.M.B ≤ R) (l : a+readSlice p.base.plan j.n ≤ t) (tE : t ≤ E) (h : red j s x t) :
    ∃ y r, red j s y r ∧ r+readSlice p.base.plan j.n ≤ t ∧
      t ≤ r+(readSlice p.base.plan j.n+28*j.M.P.upper) ∧ |y-x| ≤ 2*(j.M.B:ℤ) := by
  obtain ⟨e,seen,ne⟩ := h
  obtain ⟨r,rfl⟩ := exists_add_of_le (le_add_self.trans l)
  rw [add_comm a] at l
  have ar : a ≤ r := le_of_add_le_add_left l
  obtain ⟨y,u,f,near,⟨ur,ru⟩,seen',same⟩ := go x a (readSlice p.base.plan j.n+r) r ar le_add_self
    (by rw [add_comm]) (.inr warm) (z.safe loc tE) (fun t at' te => held fill z start loc at' (te.trans tE)) e seen
  refine ⟨y,u,⟨f,seen',same ▸ ne⟩,?_,?_,near⟩
  · rw [add_comm]
    exact add_le_add_right ur _
  · change r < u+look p.base.plan j.n at ru
    rw [look_eq (j := j)] at ru
    refine (add_le_add_right ru.le _).trans_eq ?_
    ring

#print axioms back

end
end Gacs.Paper.Frontier.Stage
