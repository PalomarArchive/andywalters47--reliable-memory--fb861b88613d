module

public import Gacs.Paper.Gap15.ClockApproach

/-! G · §16.4 → §20.2. At the first late clock the entire ordinary body is still strictly before Cut. The same proof covers earlier endpoints and gives a paid observation of any selected body pitch. -/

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

theorem full_cut (on : k < j.s.Q)
    (lo : a+j.s.high ≤ v) (hi : v ≤ b) :
    j.beforeCut o (Nineteen.place j.s o k) v := by
  have rows (w : Time) (z : w ∈ Set.Ico a v) :=
    s₀.rows w ⟨z.1,z.2.le.trans hi⟩
  have below (w : Time) (z : w ∈ Set.Ico a v) :=
    s₀.low w ⟨z.1,z.2.trans_le hi⟩
  have safe : j.pitchGuard o a v :=
    fun k q t z => s₀.safe k q t ⟨z.1,z.2.trans hi⟩
  exact ⟨j.row_resident (s₀.rows v ⟨le_self_add.trans lo,hi⟩) on,
    (j.whole_survives s₀.inside on lo safe rows below).2,
    .inr ((s₀.rows v ⟨le_self_add.trans lo,hi⟩).2.2 _ on).2⟩

theorem before_cut (on : k < j.s.Q) (lo : a+j.s.high ≤ v) (hi : v ≤ b) :
    resident j.r j.h o ⟨Nineteen.place j.s o k,v⟩ ∧ (headAt j.r j.h ⟨Nineteen.place j.s o k,v⟩).age.val < j.s.U-1 :=
  ⟨(s₀.full_cut on lo hi).1,(s₀.full_cut on lo hi).2.1⟩

theorem approach_end (on : k < j.s.Q)
    (time : a ≤ u+(bridgeLimit j.s:Time)*j.s.high) (lo : a+j.s.high ≤ b) :
    Timed j.r j.h u ⟨Nineteen.place j.s o k,b⟩ 0 (stripBudget j.s+bridgeLimit j.s) :=
  s₀.approach time le_rfl (s₀.full_cut on lo le_rfl)

theorem resume_end (on : m < j.s.Q)
    (path : Timed j.r j.h u q k d) (before : q.t ≤ a)
    (near : a ≤ q.t+(bridgeLimit j.s:Time)*j.s.high)
    (rad : radius j.r j.h q ≤ 2*j.s.Q)
    (compare : age j.r j.h q k ≤
      (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val + l*j.s.U + bridgeLimit j.s)
    (late : EarlyStrip.margin j a ≤ b) :
    Timed j.r j.h u ⟨Nineteen.place j.s o m,b⟩ l (d + joinCost j.s) := by
  have first : a+j.s.high ≤ b := by
    have h : (1:Time)*j.s.high ≤ 2820*j.s.high :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    rw [one_mul] at h
    exact (add_le_add_right h _).trans late
  exact s₀.resume path before near rad compare late le_rfl (s₀.full_cut on first le_rfl)
    ((s₀.rows b ⟨le_self_add.trans first,le_rfl⟩).2.2 m on).2

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
