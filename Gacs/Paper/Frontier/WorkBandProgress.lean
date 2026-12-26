module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandNonstall
public import Gacs.Paper.Frontier.WorkBandDirect
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §20.2. The wide clock test, restricted to one observed support,
requires the supplied centre even without a later switch. As in
Twenty.maximum the three-call margins are paid on that support. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

private theorem fromInterior {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) (d : discrete h) (x : ℤ) (a : Time)
    (g : guarded r h x a true) (y : ℤ) (b : |y-x| ≤ (s.next.B:ℤ))
    (ongoing : ∀ u v, wideWatch r h x y a u v → u ≤ v →
      (∀ t, u ≤ t → t ≤ v → decoded r h y t = decoded r h y u) →
      v+6*s.high < u+s.next.high) :
    ¬Ten.long A.L (Twenty.times s) (decoded r h) y a := by
  rintro ⟨u,v,centered,_,j,f,l,z⟩
  · have c₀ : ∀ t, u ≤ t → t ≤ v → decoded r h y t = decoded r h y u := by
      intro t a' b'
      by_contra ne
      obtain ⟨j₀,a₀,b₀,e₀⟩ := change_between (right_discrete (decoded_grid r h d)) a' ne
      exact z ⟨j₀,a₀,b₀.trans b',e₀⟩
    have margin : 6*s.high ≤ s.next.high := by
      refine le_trans ?_ (look_fits s)
      have q : 6 ≤ 2*s.Q := by have := (stages s).1; omega
      change 6 * (↑(upper s.plan.R s.n):Time) ≤ ↑(Nineteen.lookback s)
      unfold Nineteen.lookback
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) zero_le
    change u+s.next.high ≤ v at l
    change _ ∧ v ≤ a+3*s.next.high at j
    obtain ⟨t,endAt⟩ := exists_add_of_le
      (show 3*s.high ≤ v from (mul_le_mul_of_nonneg_right
        (by norm_num : (3:Time) ≤ 6) zero_le).trans (margin.trans (le_add_self.trans l)))
    have less : t ≤ v := by rw [endAt]; exact le_add_self
    have rent : u+3*s.high ≤ t := by
      apply le_of_add_le_add_left (a:=3*s.high)
      rw [← endAt,← add_assoc,add_comm (3*s.high) u,add_assoc,← add_mul]
      exact (add_le_add_right (show (3+3)*s.high ≤ s.next.high by norm_num;exact margin) _).trans l
    have start := c₀ _ (le_self_add (a:=u)) (rent.trans less)
    have front : a+3*s.high ≤ u+3*s.high := add_le_add_left centered _
    have back : t+3*s.high ≤ a+3*s.next.high := by
      rw [add_comm,← endAt];exact j.2
    have late := ongoing (u+3*s.high) t ⟨g,b,front,back,start.symm ▸ f⟩ rent
      (fun z lo hi => (c₀ z (le_self_add.trans lo) (hi.trans less)).trans start.symm)
    rw [show (6:Time)*s.high = 3*s.high+3*s.high by ring,← add_assoc,
      add_comm t,← endAt,add_right_comm u] at late
    exact l.not_gt (lt_of_add_lt_add_right late)

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

theorem cannotWait (init : j.startBirth) (keep : KeepCenter j) (e : j.Pending)
    (dry : uninterrupted goal e) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have impossible := noCase goal e dry keep
  have room := Assembly.receiver.room goal
  exact e.recordBound (Stage.paid room j) room init
    (fun h => (impossible h).elim) (fun h => (impossible h).elim)
    (fun h => (impossible h).elim) (fun h => (impossible h).elim)

theorem progress (init : j.startBirth) (keep : KeepCenter j) : Progress j := by
  refine ⟨fun e => minimum j e (Assembly.receiver.room goal) init,?_⟩
  intro x y a guard near dry
  apply fromInterior j.r j.h j.gridline x a guard y near
  intro u v watched order holds
  exact cannotWait goal j init keep ⟨x,y,a,u,v,watched,order,holds⟩ dry

end
end Gacs.Paper.Frontier.WorkBand.Cycle
