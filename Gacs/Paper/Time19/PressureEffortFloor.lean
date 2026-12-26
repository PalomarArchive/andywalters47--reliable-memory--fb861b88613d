module

public import Gacs.Paper.Time19.PressureEffortPay

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem paidSwitch (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (core : stands e c k u) :
    ∀ t, u ≤ t → t ≤ b → ∀ i : Address e.j.s, switch e.j.h (body e.j c i.val) t → stands e c i t →
      met e.j.s u t (datedAge e c k u) (effort e c i t) := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → u ≤ t → t ≤ b →
      ∀ i : Address e.j.s, switch e.j.h (body e.j c i.val) t → stands e c i t →
      met e.j.s u t (datedAge e c k u) (effort e c i t) from fun t => this _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date lo hi i sw st
    have good := ok.before hi
    obtain ⟨l,q,lq,qt,prior,dt,stamp,seen,on,act,hist,const⟩ := effortSwitch seed good st sw
    rcases le_total l u with head|after
    · exact met.start (dt.trans (add_le_add_left head _)) (effort.base seed good st mid core lo)
    have before := qt.le.trans hi
    have short : ∀ v, v ≤ q → ⌊v⌋₊ < n := fun _ h =>
      lt_of_le_of_lt (Nat.floor_mono h) (prior.trans_eq date)
    have pay : ∀ z, stands e c z q → effort e c z q + 2 ≤ effort e c i t →
        met e.j.s u t (datedAge e c k u) (effort e c i t) := by
      intro z old two
      have count := closeEffort seed (ok.before before) mid core (after.trans lq) old
        (fun v lower upper mark was =>
          ih _ (short _ upper) _ rfl lower (upper.trans before) z mark was)
      exact count.delay (dt.trans (add_le_add_left lq _)) two
    rcases previousKind act on st.on with old|born
    · have was : stands e c i q := hist.stood st ⟨old,
        (congrArg Subtype.val (captured act old st.on).1).symm.trans st.addr⟩
      by_cases ready : (col e.j c i.val q).marchWait.val ≤ Seventeen.pause →
          mayMarch (cells (atCol e.j c i.val q))
      · have due := effortOne seed good st was qt.le act ready
        have atL := ih _ (short _ lq) _ rfl after (lq.trans before) i stamp 
          (was.back (by unfold markedAt Stage.data; rw [←seen]; exact was.mark) lq fun v hv => .inr (const v hv))
        exact atL.delay dt ((Nat.succ_le_succ (effortLater seed (ok.before before) lq seen)).trans due)
      obtain ⟨low,failed⟩ := not_imp.mp ready
      obtain ⟨z,prev,price⟩ := effortFail seed good st was qt.le act low failed
      exact pay z prev price
    have here := ok.clear.stay seed ok.cap core (after.trans lq) before
    obtain ⟨z,prev,price⟩ := effortBirth seed good st here mid born hist act
    exact pay z prev price

theorem effortFloor : EffortFloor := by
  intro seed g e c b ok k mid a early core i st
  have bound := closeEffort seed ok mid core early st
    (fun v lo hi => paidSwitch seed ok mid core v lo hi i)
  unfold met at bound
  rwa [show effort e c i b + 1 + p₁ = effort e c i b + p₁ + 1 by omega] at bound

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
