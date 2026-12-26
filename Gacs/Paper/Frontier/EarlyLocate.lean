module

public import Gacs.Paper.Frontier.StartFloor
public import Gacs.Paper.Frontier.WorkBandRunChecks

/-! §§19.4–20.3 → §21.3. An occupied jump from vacancy during the
initial period is still a capture of the current block, even though
the later date-zero test cannot be used. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

open Ten (birth)
variable {s : Level} {L A : Layer} {x : ℤ} {t : Time}

/-- Look back to the actual empty left limit. The time-zero direct
guard covers the whole earlier interval, including the vacancy samples. -/
theorem earlyFound (r : Reader s L A) (h : History ℤ L.S)
    (d : discrete h) (safe : protectedReads r h) (uniq : Twenty.standard r)
    (g : Twenty.guarded r h x 0 true) (date : t ≤ s.next.high)
    (b : birth A.L (decoded r h) x t) : found r h x t := by
  obtain ⟨alive,v,⟨u,lt,prior⟩,absent⟩ := b
  have bound : t ≤ 0+2*s.next.high := by rw [zero_add,two_mul];exact date.trans le_self_add
  have old : leftValue (decoded r h) x t A.L.vacancy.vac := by
    refine ⟨u,lt,fun y later before => ?_⟩
    have early := before.le.trans bound
    have ok : ¬Nineteen.marked s L h x y := by
      have pos := (limits s.next).2.2.1.trans_le (limits s.next).2.2.2.1
      exact fun bad => g y ⟨by positivity,early.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩
          ⟨x,Ten.center_in (limits s.next).2.1 _ _,(marked_iff r h x y).mpr bad⟩
    exact Twenty.blank r h uniq ok (by rw [prior y later before];exact absent)
  have sw : switch (decoded r h) x t :=
    Or.inr ⟨v,⟨u,lt,prior⟩,fun q => absent (q ▸ alive)⟩
  obtain ⟨cap,ok,eq⟩ :=
    capture_at_switch r h d alive sw (read_prior r h safe g zero_le bound)
  exact ⟨⟨cap.1,ok,eq⟩,alive,old,eq.trans (raw_at r h d cap)⟩

end Stage
end
end Gacs.Paper.Frontier
