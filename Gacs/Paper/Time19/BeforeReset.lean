module

public import Gacs.Paper.Time19.TwoDates

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
variable {b d y : Time} {n i k : ℕ}

theorem highDrift (h : LiveWindow j o lo b t (j.s.Q/2)) (on : n < j.s.Q)
    (start : b ≤ u) (mid : u ≤ v) (stop : v ≤ t)
    (short : v ≤ u+shiftBack j.s)
    (old : ∀ y ∈ Set.Icc u v, ¬lowAt j o y n) :
    atPitch j o v n ≤ atPitch j o u n + 120000002 := by
  let x := Nineteen.place j.s o n
  have run := h.run n on start mid stop
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span (n:=60000000) run g (by simpa only [shiftBack,Nat.cast_ofNat] using short)
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have move : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have before := g.point (Nat.le_of_succ_le l)
      have large : ¬(age i).val ≤ j.s.compute+j.s.Q := old _ ⟨before.1,before.2.1⟩
      have step := (ordinary_upper move).resolve_right (fun d => large (d.1.le.trans zero_le))
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (j.A.F (j.h x v)).age.val ≤ (j.A.F (j.h x u)).age.val + 120000002
  omega

theorem firstUpper (h : LiveWindow j o lo b t (j.s.Q/2)) :
    atPitch j o b (j.s.Q/2)+j.s.Q ≤ j.s.U+3 := by
  have good := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have twice : lo+j.s.high+j.s.high ≤ b := by
    rw [add_assoc,←two_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans h.mature.le
  obtain ⟨u,split⟩ := exists_add_of_le (le_add_self.trans twice : j.s.high ≤ b)
  rw [add_comm] at split
  have early : lo+j.s.high ≤ u := le_of_add_le_add_right (twice.trans split.le)
  have ub : u < b := (lt_add_of_pos_right _ good).trans_eq split.symm
  have before := h.start.low u ⟨le_self_add.trans early,ub⟩
  have on := Nat.lt_of_succ_lt h.start.inside.2
  have run : MemberRun j.A (Nineteen.place j.s o (j.s.Q/2)) u b :=
    ⟨j.ground,ub.le,fun _ d =>
      ((h.start.rows _ ⟨le_self_add.trans (early.trans d.1),d.2⟩).2.2 _ on).2,
      fun _ d => h.start.safe _ on _ ⟨le_self_add.trans (early.trans d.1),d.2⟩⟩
  have drift := j.body_drift (n:=1) run (by simpa using split.le)
    (fun _ d => (h.start.before_cut on (early.trans d.1) d.2).2)
  change atPitch j o b (j.s.Q/2) ≤ atPitch j o u (j.s.Q/2) + 2*1+2 at drift
  change atPitch j o u (j.s.Q/2)+j.s.Q < j.s.U at before
  omega

end
end Gacs.Paper.Frontier.Time19
