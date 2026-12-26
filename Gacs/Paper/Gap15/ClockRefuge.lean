module

public import Gacs.Paper.Gap15.ClockOpenRow
public import Gacs.Paper.S17.PatchChoice

/-! G · §16.4 → §20.2. At least one of the two §17 central cones is protected throughout the entire ongoing wait. The argument uses the actual shifted age of the wide test. There is no assumption that a second upper switch occurs. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


theorem band : j.protectedBand e.y e.a e.u e.v :=
  j.arm_watch e.watched.1 e.watched.2.1
    (e.watched.2.2.1.trans_lt (lt_add_of_pos_right _ (by
      have := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1;positivity)))
    e.watched.2.2.2.1

theorem cone_hit {o edge : Time} (on : k < j.s.Q) (early : o+j.s.high ≤ t) (late : t ≤ edge)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) t true) :
    ∃ z w, j.strike e.y o edge z w ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
  by_contra! none
  apply bad
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  apply (none z w _).not_ge close
  have where' := test_band (s:=j.s) (x:=e.y) on (y:=Nineteen.place j.s e.y k) (by simp) close
  have inside := Ten.in_I.mp where'
  simp only [Bool.false_eq_true,ite_false] at inside
  refine ⟨?_,?_,high.trans (add_le_add_left late _),hit⟩
  · unfold reach
    omega
  rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at low
  exact lt_of_add_lt_add_right (early.trans_lt low)

theorem two_tests {o : Time} (band : j.protectedBand e.y e.a o e.v)
    {l : ℕ} (left : k < j.s.Q) (right : l < j.s.Q)
    (apart : k+30 ≤ l) (start : o+j.s.high ≤ a) (stop : a ≤ e.v)
    (start' : o+j.s.high ≤ b) (stop' : b ≤ e.v)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) a true) :
    guard j.M j.h (Nineteen.place j.s e.y l) b true := by
  by_contra fail
  obtain ⟨y,u,first,within⟩ := e.cone_hit (o:=o) left start stop bad
  obtain ⟨z,v,other,near⟩ := e.cone_hit (o:=o) right start' stop' fail
  have close := (j.near_hit band first other).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have h : (k:ℤ)+30 ≤ l := by exact_mod_cast apart
  have w := mul_le_mul_of_nonneg_right h pos.le
  rw [add_mul] at w
  unfold Nineteen.place at near within
  rw [abs_le] at near within
  unfold Restore.near at close
  omega

theorem refuge {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (room : 400000000 ≤ j.s.plan.R) :
    ∃ i, Core j.s i ∧ j.cleanStrip e.y i 1000000000 (o+j.s.high) e.v := by
  have sz := patch_size (s:=j.s) room
  let i := j.s.Q/2-2000000000
  let l := j.s.Q/2+2000000000
  have left : Core j.s i := ⟨sz,by unfold i;omega,by unfold i;omega⟩
  have right : Core j.s l := ⟨sz,le_rfl,by unfold l;omega⟩
  by_cases good : j.cleanStrip e.y i 1000000000 (o+j.s.high) e.v
  · exact ⟨i,left,good⟩
  unfold cleanStrip at good
  push Not at good
  obtain ⟨k,h,t,ht,bad⟩ := good
  refine ⟨l,right,?_⟩
  intro k' h' b hb
  have gap : k+30 ≤ k' := by unfold around at h h'; unfold i at h; unfold l at h'; omega
  exact e.two_tests band (Nat.lt_of_succ_lt (around.inner left.space h).2)
    (Nat.lt_of_succ_lt (around.inner right.space h').2) gap ht.1 ht.2 hb.1 hb.2 bad

end Stage.Pending

end
end Gacs.Paper.Frontier
