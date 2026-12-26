module

public import Gacs.Paper.Gap15.ClockPriorBase

/-! G · §16.4 → §20.2. An actual late interior reading bounds the remaining wait on every resident, starting one thaw interval earlier. The earlier members and all extensions get their ages from the ordinary clock argument. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}

namespace BodyStrip
variable {j : Stage p e} (s₀ : j.BodyStrip o a b i)

include s₀

theorem high_body (endAt : EarlyStrip.margin j (nearEnd j.s a) = b)
    (high : ¬j.belowAt o i b) :
    j.s.U ≤ (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val + 3000*j.s.Q := by
  let x := Nineteen.place j.s o i
  have on := Nat.lt_of_succ_lt s₀.inside.2
  have early : EarlyStrip.margin j a ≤ b :=
    (j.margin_inside a).trans (le_self_add.trans endAt.le)
  have run : MemberRun j.A x (EarlyStrip.margin j a) b :=
    ⟨j.ground,early,fun v h => ((s₀.rows v ⟨le_self_add.trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => s₀.safe _ on _ ⟨le_self_add.trans h.1,h.2⟩⟩
  have safe (v : Time) (z : v ∈ Set.Icc (EarlyStrip.margin j a) b) :
      (j.A.F (j.h x v)).age.val < j.s.U - 1 := by
    have t : a+j.s.high ≤ v := by
      have h : (1:Time)*j.s.high ≤ 2820*j.s.high :=
        mul_le_mul_of_nonneg_right (by norm_num) zero_le
      rw [one_mul] at h
      exact (add_le_add_right h _).trans z.1
    exact (s₀.before_cut on t z.2).2
  have drift := j.body_drift run (endAt.ge.trans (j.margin_date a).le) safe
  change (stateRow j.r j.h o b i).age.val ≤
    (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val + _ + _ at drift
  unfold belowAt at high
  have := (stages j.s).1
  omega

theorem price_end (endAt : EarlyStrip.margin j (nearEnd j.s a) = b)
    (high : ¬j.belowAt o i b) :
    Intact.initial j o (nearEnd j.s a) v (b+(splitSpan j.s:Time)*j.s.high) := by
  rw [← endAt]
  apply j.close_base
  intro x u lo hi now
  have z := s₀.margin_lower lo (hi.trans endAt.le) now
  have q := s₀.high_body endAt high
  unfold Gap15.shrinkAges at z
  omega

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
