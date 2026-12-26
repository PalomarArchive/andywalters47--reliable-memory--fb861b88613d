module

public import Gacs.Paper.Gap15.ClockPinWave

/-! G · §16.4 → §20.2. A frozen extension observed more than three lower dwells into an undamaged interval is a genuine new activation in the preceding dwell. The old latent pin may have any value. -/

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

theorem arm_pin_at_switch (dry : j.clearBand o a b) (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (flag : (headAt j.r j.h ⟨x,v⟩).frozen.val ≠ 0) (sw : switch j.h x v) :
    ∃ m, j.arose o m v := by
  have l : 0 < v := zero_le.trans_lt (lt_of_not_ge deep)
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite l sw
  obtain ⟨_,g⟩ := j.clear_view dry _ v deep hi now v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  have occ := (j.late_prior dry deep hi now next).1
  obtain ⟨u,_,_,_,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next occ g
  have fresh : ¬(headAt j.r j.h ⟨x,w⟩).kind.live := by
    intro alive
    apply flag
    have old : (j.data x u).kind.live := by
      change (headAt j.r j.h ⟨x,u⟩).kind.live
      rw [(j.data_eq eq 0).1]
      exact alive
    exact extension_cold (j.physical _ _ _ hit) old now.1 out
  obtain ⟨m,rfl,made⟩ := j.on_arm now out
  exact ⟨m,made,sw,w,next,fresh⟩

theorem arm_pin (dry : j.clearBand o a b) (deep : a+3*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (flag : (headAt j.r j.h ⟨x,v⟩).frozen.val ≠ 0) :
    ∃ u, a ≤ u ∧ u ≤ v ∧ v < u+j.s.high ∧ ∃ m, j.arose o m u := by
  rw [show a+3*j.s.high = a+2*j.s.high+j.s.high by ring] at deep
  have late : ¬j.fresh a v := (le_self_add.trans_lt deep).not_ge
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view dry _ _ late hi now) now.1 (le_add_self.trans deep.le)
  obtain ⟨u,uv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have lag : v < u+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have pressure : a+2*j.s.high < u := lt_of_add_lt_add_right (deep.trans lag)
  refine ⟨u,le_self_add.trans pressure.le,uv,lag,?_⟩
  have same := (j.data_eq eq 0).1
  rw [same] at out flag
  exact j.arm_pin_at_switch dry pressure.not_ge (uv.trans hi)
    (by simpa only [resident,same] using now) out flag sw

end Stage

end
end Gacs.Paper.Frontier
