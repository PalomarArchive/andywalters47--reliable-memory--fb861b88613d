module

public import Gacs.Paper.Gap15.ClockInwardBirth

/-! G · §16.4 → §20.2. A low-age extension surviving at least one full death window had to see support on its inner side, unless animated again. Both cases give a real inward step in at most 267 maximum dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

theorem inward_step (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : j.thin o x v n) (cap : n ≤ Gap15.stopAt j.s)
    (lo : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u) (hi : v ≤ b)
    (time : u+267*j.s.high ≤ v) : j.inward o x u v n := by
  have old : a+2*j.s.high ≤ u := le_self_add.trans lo
  by_cases live : ∀ t ∈ Set.Icc (u+j.s.high) v, j.thin o x t n
  case neg =>
    push Not at live
    obtain ⟨t,d,n⟩ := live
    exact j.inward_birth f dry now cap old hi d.1 d.2 n
  have c : IntervalChecks j.M j.h x (u+j.s.high) v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (live t ⟨l,r⟩).1.1).1,fun t l r => ?_⟩
    have h : a+2*j.s.high < t := old.trans_lt
      ((lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)).trans_le l)
    exact (j.clear_view dry _ t h.not_ge (r.trans hi) (live t ⟨l,r⟩).1 t le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,l,r,off⟩ := (actualPurge j).interrupt c (by
    change u+j.s.high+266*j.s.high ≤ v
    rwa [show u+j.s.high+266*j.s.high = u+267*j.s.high by ring])
  have run := live t ⟨l,r⟩
  have t₀ : u ≤ t := le_self_add.trans l
  obtain ⟨y,res,rad,age'⟩ := j.inward_read f run cap
    (j.zero_clear f dry (lo.trans t₀) (r.trans hi)) off
  refine ⟨t,⟨t₀,r⟩,y,res,?_,age'⟩
  unfold radius at rad ⊢
  rw [← j.same_address run.1 now.1]
  exact rad


end Stage

end
end Gacs.Paper.Frontier
