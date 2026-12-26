module

public import Gacs.Paper.Frontier.DuetRetireSide

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

/-- Extend the watch on just the adjacent columns of a protected pitch.
The whole rim is never assumed to remain protected through capture. -/
theorem Cut.localColumn (h : Cut e w z b) (ba : b ≤ a) {n : ℕ}
    (mid : Stage.inside j.s i 110)
    (free : ∀ k, Stage.around i 110 k →
      Fourteen.guard j.M j.h (Nineteen.place j.s e.x k) e.u true)
    (near : Stage.around i 108 n) :
    Seventeen.Locus.Column j.A (Nineteen.place j.s e.x n) a e.u := by
  have paid : seedAt j.s w+2*j.s.high < a :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817)
      zero_le)).trans_lt (h.paid.trans_le ba)
  have warm : seedAt j.s w+j.s.high < a :=
    lt_of_le_of_lt (add_le_add le_rfl (by rw [two_mul];exact le_self_add)) paid
  have ready : j.s.high ≤ a := le_add_self.trans warm.le
  have field (k) (around : Stage.around i 110 k) (v : Time) (deep : seedAt j.s w ≤ v)
      (last : v ≤ e.u) : Fourteen.guard j.M j.h (Nineteen.place j.s e.x k) v true :=
    shieldBack e h.dry (Nat.lt_of_succ_lt (Stage.around.inner mid around).2)
      (free k around) deep last
  refine ⟨j.ground,rfl,rfl,rfl,ready,?_,?_⟩
  · intro v d _
    have test := field n (near.weaken (by decide)) v
      (le_self_add.trans (warm.le.trans d.1.le)) d.2
    exact ⟨⟨fun _ l => False.elim ((ready.trans_lt d.1).not_ge l),fun _ => test⟩,test⟩
  intro side v date u vu fee
  have deep : seedAt j.s w+j.s.high < u := by
    change v < u+j.s.high at fee
    rw [two_mul,←add_assoc] at paid
    exact lt_of_add_lt_add_right ((paid.trans_le date.1).trans fee)
  have ax : Fourteen.guard j.M j.h (Gap15.near j.A (Nineteen.place j.s e.x n) side) u true := by
    have hi := Stage.around.inner mid (near.weaken (by decide))
    cases side
    · cases n with
      | zero => omega
      | succ m =>
        rw [(j.pitch_next e.x m).2]
        exact field _ (by unfold Stage.around at near ⊢;omega) u
          (le_self_add.trans deep.le) (vu.trans date.2)
    rw [(j.pitch_next e.x n).1]
    exact field _ (by unfold Stage.around at near ⊢;omega) u
      (le_self_add.trans deep.le) (vu.trans date.2)
  exact ⟨⟨fun _ l => False.elim ((le_add_self.trans_lt deep).not_ge l),fun _ => ax⟩,ax⟩

theorem Cut.ofRest (h : Cut e w z b)
    (r : Resting j e.x b (e.u-18*j.s.high) a) :
    ∃ i, j.s.Q/2+200 ≤ i ∧ i ≤ j.s.Q/2+600 ∧ Tail e a (e.u-18*j.s.high) i := by
  obtain ⟨i,left,right,mid,free⟩ := spare e
  refine ⟨i,left,right,r.time.2,tsub_le_self,h.budget r.short,
    fun _ near => h.localColumn r.time.1 mid free near,r.row,r.cold,?_,?_⟩
  · intro t date k near child
    exact r.shutAt t date k (by unfold Stage.around at near;unfold Twelve.center;omega) child
  unfold Stage.inside at *
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

