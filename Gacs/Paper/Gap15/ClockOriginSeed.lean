module

public import Gacs.Paper.Gap15.ClockOriginStart

/-! G · §19.5 → §20.2. Every retained capture supplies its own ordinary two-dwell seed. The guard starts one dwell before that seed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


def seedAt (s : Level) (w : Time) := leadIn s w + s.high

theorem seed_date (cost : 3*s.high ≤ w) : seedAt s w + 2*s.high = w := by
  rw [seedAt,leadIn,add_assoc,show s.high+2*s.high = 3*s.high by ring]
  exact tsub_add_cancel_of_le cost

theorem from_capture (room : 400000000 ≤ j.s.plan.R) (stamp : captures j.r j.h e.y w)
    (cost : 3*j.s.high ≤ w) (hi : w ≤ b) :
    e.twoWarm (seedAt j.s w) b (j.s.Q/2) := by
  have rule := seed_date cost
  have read (t : Time) (l : seedAt j.s w ≤ t) (r : t ≤ w) :=
    stamp.2.1 t r (rule.ge.trans (add_le_add_left l _))
  have sz := patch_size (s:=j.s) room
  refine ⟨by omega,by omega,rule.le.trans hi,?_,?_⟩
  · exact fun t d early => (read _ d.1 (early.le.trans rule.le)).1
  intro t g
  have right := (read _ g.1 (g.2.trans ((add_le_add le_rfl
    (by rw [two_mul];exact le_self_add)).trans rule.le))).2
  have pos : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have q := Nat.mul_le_mul_right j.s.Q (room.trans (Nat.le_mul_of_pos_right _ pos))
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at right
  unfold openAge Level.U Level.stop Level.growing
  omega

theorem boundary_late (s : Level) (t : Time) :
    t+2*s.high < t+(lead s:Time)*s.high := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right _ pos
  exact_mod_cast (show 2 < lead s by unfold lead;omega)

end Stage.Pending

end
end Gacs.Paper.Frontier
