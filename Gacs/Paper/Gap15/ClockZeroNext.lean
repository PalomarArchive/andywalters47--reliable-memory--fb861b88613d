module

public import Gacs.Paper.Gap15.ClockZeroRead

/-! G · §16.4 → §20.2. Two disjoint Purge windows cannot both be saved by a last-age contact. Thus a sufficiently long-lived zero arm forces another such arm one pitch farther out, 810 dwells or less earlier. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {d : Bool} {c : Time}

theorem zero_next (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : j.zeroArm o x v) (out : arm j.s d (headAt j.r j.h ⟨x,v⟩).addr.val)
    (hi : v ≤ b) (lo : a+2*j.s.high ≤ c) (enough : c+810*j.s.high ≤ v) :
    ∃ t ∈ Set.Icc c v, j.zeroArm o (Gap15.near j.A x d) t ∧
      (headAt j.r j.h ⟨Gap15.near j.A x d,t⟩).addr.val =
        (headAt j.r j.h ⟨x,v⟩).addr.val + sign d := by
  have hp : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have chain (k : Time) (good : k+266 ≤ 810) :
      c+k*j.s.high+266*j.s.high ≤ c+810*j.s.high := by
    rw [add_assoc,← add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right good hp.le) _
  have z := chain 2 (by norm_num)
  have w := chain 540 (by norm_num)
  have left : c+j.s.high < c+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact lt_add_of_pos_right _ hp
  obtain ⟨u,⟨l,r⟩,one⟩ := j.zero_read dry now out hi
    (lo.trans_lt (le_self_add.trans_lt left)) (z.trans enough)
  rcases one with found|one
  · exact ⟨u,⟨le_self_add.trans l,r.trans (z.trans enough)⟩,found⟩
  obtain ⟨t,⟨q,s⟩,two⟩ := j.zero_read dry now out hi
    (lo.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num) hp))) (w.trans enough)
  rcases two with found|two
  · exact ⟨t,⟨le_self_add.trans q,s.trans (w.trans enough)⟩,found⟩
  have grid : |Gap15.near j.A x d - x| ≤ (j.s.B:ℤ) := by
    change |Ten.shift x d j.s.B - x| ≤ _
    cases d <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
  have band := j.arm_quiet dry now.1 grid lo (s.trans (w.trans (enough.trans hi)))
  have short : t ≤ c+Locus.reachSpan j.s := by
    apply (s.trans w).trans
    unfold Locus.reachSpan
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact_mod_cast (show 810 ≤ 10000000*j.s.Q by have := (stages j.s).1;omega)
  have end' := j.port_short f band (le_add_self.trans lo) (left.trans_le l) short one two
  exfalso
  refine end'.not_ge ((add_le_add_left r _).trans (le_trans ?_ q))
  rw [show c+2*j.s.high+266*j.s.high+267*j.s.high = c+535*j.s.high by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) hp.le) _


end Stage

end
end Gacs.Paper.Frontier
