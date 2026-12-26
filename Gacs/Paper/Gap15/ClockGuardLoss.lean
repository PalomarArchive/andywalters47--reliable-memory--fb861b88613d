module

public import Gacs.Paper.Gap15.ClockNoScar

/-! G · §16.4 → §20.2. A missed restart requires direct damage close enough to compromise a member guard. The protected clock still has a six-width age reserve during the sixty-million-dwell service interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


theorem guard_loss {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (lo : o+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (left : e.interval a b m) (young : e.reserveAt b m)
    (jump : b ≤ u) (span : u ≤ b+36*j.s.high)
    (end' : b+62000000*j.s.high ≤ e.v) (missing : ¬e.restored b u) :
    ∃ k < j.s.Q, ∃ t ∈ Set.Ioc b (u+3*j.s.high), ∃ z w,
      j.strike e.y o e.v z w ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) ∧
      ¬guard j.M j.h (Nineteen.place j.s e.y k) t true := by
  have bound : u+3*j.s.high ≤ b+61000000*j.s.high := by
    apply (add_le_add span le_rfl).trans
    rw [add_assoc,←add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have stop := bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by norm_num : (61000000:Time) ≤ 62000000) zero_le))
  have cost : u+j.s.high+2*j.s.high = u+3*j.s.high := by ring
  have ab : a ≤ b := le_self_add.trans warm
  have bad : ¬j.pitchGuard e.y b (u+3*j.s.high) := by
    intro ok
    have rows := e.across_untouched band f room lo warm left young stop (stop.trans end') ok
    refine missing ⟨u+j.s.high,le_rfl,(le_self_add.trans cost.le).trans bound,
      cost.le.trans (stop.trans end'),?_⟩
    intro w g d
    exact rows _ ⟨ab.trans (jump.trans (le_self_add.trans g.1)),d.le.trans cost.le⟩
  unfold pitchGuard at bad
  push Not at bad
  obtain ⟨k,on,t,h,fail⟩ := bad
  have l := ab.trans h.1
  have right := h.2.trans (stop.trans end')
  have lb : b < t := lt_of_not_ge fun early => fail ((e.body f left).safe k on t ⟨l,early⟩)
  obtain ⟨z,w,g,x⟩ := e.cone_hit (o:=o) on (lo.trans l) right fail
  exact ⟨k,on,t,⟨lb,h.2⟩,z,w,g,x,fail⟩


end Stage.Pending

end
end Gacs.Paper.Frontier
