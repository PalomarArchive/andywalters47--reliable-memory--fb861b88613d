module

public import Gacs.Paper.Gap15.ClockPorts

/-! G · §16.4 → §20.2. Warm ordinary rows through the first late clock. A member can neither activate nor use a split blocker in this interval. Frozen calls are the only exceptions left for the body. -/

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

/-- A late, observed successor always has a present predecessor
and a complete observation interval inside the strip. -/
theorem late_prior (dry : j.clearBand o a b) (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (next : Seven.nextSwitch j.h x w v) :
    j.M.L.present (j.h x w) ∧ v ≤ w+j.s.high ∧ a+j.s.high < w := by
  obtain ⟨test,g⟩ := j.clear_view dry x v deep hi now v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  have old : j.M.L.present (j.h x w) := by
    rcases prior_live j.A j.ground test now.1 with ⟨z,_⟩|⟨x₀,d₀,h₀⟩
    · have pos := zero_le.trans_lt next.1
      exact False.elim (pos.ne' z)
    have interval : leftValue j.h x v (j.h x w) :=
      ⟨w,next.1,fun _ l u => throughout j.ground.regular.right next l.le u⟩
    rwa [left_unique interval d₀]
  have lag : v ≤ w+j.s.high :=
    Fourteen.upper j.ground.tests next old (arm_self _ g) j.ground.regular.right
  have bound : a+2*j.s.high < v := lt_of_not_ge deep
  rw [two_mul,← add_assoc] at bound
  exact ⟨old,lag,lt_of_add_lt_add_right (bound.trans_le lag)⟩

/-- This uses the one protected interior clock before the first
late date. Neither uninterrupted membership nor an entire chain
of address equalities is required as an input. -/
theorem body_switch {i : ℕ}
    (f : Gap15.funded j.s) (inner : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (m : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (next : Seven.nextSwitch j.h x w v) :
    ¬j.crosses x w v ∧ ((headAt j.r j.h ⟨x,w⟩).frozen.val = 0 → j.ordinary x w v) := by
  have entry := le_self_add.trans (j.late_prior dry deep hi now next).2.2.le
  obtain ⟨n,hn,rfl⟩ := j.in_pitch now m
  have h : w ∈ Set.Ico a b := ⟨entry,next.1.trans_le hi⟩
  have whole := j.whole_until f inner warm safe low ⟨h.1,h.2.le⟩
  let z := headAt j.r j.h ⟨Nineteen.place j.s o n,w⟩
  have early : z.age.val < j.s.U-1 :=
    lt_trans (Nat.lt_succ_self _) (whole_early whole inner hn (low _ h))
  refine ⟨fun c => early.ne c.2.1,fun cold => .inl ⟨?_,cold,.inr ?_,early,.inr (whole.2.2 n hn).2⟩⟩
  · have k : z.kind = .member := (whole.2.2 n hn).2
    change z.kind.live;rw [k];trivial
  intro u wu uv
  have k : u ∈ Set.Icc a b := ⟨entry.trans wu,uv.le.trans hi⟩
  exact ports_no_split (j.whole_read hn (j.whole_until f inner warm safe low k) (safe _ hn u k))

end Stage

end
end Gacs.Paper.Frontier
