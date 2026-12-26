module

public import Gacs.Paper.Gap15.ClockRefugeWarm

/-! G · §16.4 → §20.2. The first search interval is long enough for an entire terminal sweep. No ordinary start on it precludes every settled reading, including a cohort that would refresh its color. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


def windowEnd (s : Level) (t : Time) := t + ((3000000000000*s.Q:ℕ):Time)*s.high

def opens (u b : Time) :=
  ∃ a k, u+j.s.high ≤ a ∧ a ≤ windowEnd j.s u ∧ e.twoWarm a b k

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem paid_area (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (q : u ≤ windowEnd s a + 36*s.high) :
    windowEnd s u ≤ a+(bridgeLimit s:Time)*s.high ∧
      a+(bridgeLimit s:Time)*s.high ≤ a+((s.plan.R*s.Q/2:ℕ):Time)*s.high := by
  have bound : 10000000000000000 ≤ s.plan.R :=
    (by decide : 10000000000000000 ≤ Lift21.wideEnough).trans room
  have price := Nat.mul_le_mul_right s.Q bound
  have width := (stages s).1
  constructor
  · unfold windowEnd at q ⊢
    apply (add_le_add q le_rfl).trans
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ zero_le
    suffices 3000000000000*s.Q + (36 + 3000000000000*s.Q) ≤ bridgeLimit s by
      exact_mod_cast this
    unfold bridgeLimit
    omega
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply Nat.cast_le.mpr
  unfold bridgeLimit
  omega

theorem start_from_settled (room : 400000000 ≤ j.s.plan.R)
    (date : u+3*j.s.high ≤ v) (near : v ≤ windowEnd j.s u)
    (last : v ≤ b) (row : Nineteen.settled j.r j.h e.y v) : e.opens u b := by
  let a := v - 2*j.s.high
  have cut : u+j.s.high+2*j.s.high ≤ v :=
    le_trans (le_of_eq (by ring)) date
  have h : a + 2*j.s.high = v := tsub_add_cancel_of_le (le_add_self.trans cut)
  have lo := le_of_add_le_add_right (cut.trans_eq h.symm)
  have l : a ≤ v := le_self_add.trans_eq h
  have sample (t : Time) (s : a ≤ t) (r : t ≤ v) :=
    row t r (h.ge.trans (add_le_add_left s _))
  have sz := patch_size (s:=j.s) room
  refine ⟨a,j.s.Q/2,lo,l.trans near,by omega,by omega,h.le.trans last,?_,?_⟩
  · exact fun t s head => (sample t s.1 (head.le.trans h.le)).1
  intro t g
  have right := (sample t g.1 (g.2.trans ((add_le_add le_rfl
    (by rw [two_mul];exact le_self_add)).trans h.le))).2
  have pos : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have q := Nat.mul_le_mul_right j.s.Q (room.trans (Nat.le_mul_of_pos_right _ pos))
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at right
  unfold openAge Level.U Level.stop Level.growing
  omega


end Stage.Pending

end
end Gacs.Paper.Frontier
