module

public import Gacs.Paper.Frontier.DuetOwnerGoal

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

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

open scoped Control
theorem youngAtDate {x y : ℤ} {dateOf : Time} (init : j.startBirth)
    (sight : deepPast j.s j.L j.h x dateOf) (small : dateOf ≤ reachSpan j.s)
    (near : 25*|y-x| ≤ (j.s.next.B:ℤ)) (date : t ≤ dateOf)
    (low : t ≤ 4*j.s.high) (alive : (j.data y t).kind.live) :
    (j.data y t).kind = .germ ∧ (j.data y t).core.val.age.val ≤ 6 := by
  have width : 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 210 ≤ j.s.Q from (stages j.s).1)
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have clear : FirstHue.cone j y 6 t := by
    intro z edge w when
    apply Fourteen.cover
    rintro r _ cost ⟨l,inside,bad⟩
    have dist : 100*|l-x| ≤ 9*(j.s.next.B:ℤ) := by
      change |z-y| ≤ ((6:ℕ):ℤ)*j.s.B at edge
      change l ∈ Ten.I j.s.B z true at inside
      have bound := Ten.in_I.mp inside
      simp only [ite_true] at bound
      rw [abs_le] at edge
      have before : 25*(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 25)).trans near
      have after : 25* -(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 25)).trans near
      rcases le_total 0 (l-x) with b|b
      · rw [abs_of_nonneg b];omega
      rw [abs_of_nonpos b];omega
    have span : dateOf < attribSpan j.s := lt_of_lt_of_le
      (lt_add_of_le_of_pos small (by positivity : 0 < 6*j.s.high)) (inside_full j.s)
    exact sight l dist r (cost.trans (add_le_add_left (when.trans date) _))
      (span.trans_le le_add_self) bad
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have funds := (Gap15.affordable room).cover
  unfold lossJ budgetJ at funds
  rw [show attribUnits = 846302829 by decide] at funds
  have n := (stages j.s).1
  have early : t < ((6+1:ℕ):Time)*j.s.low := by
    have rate := (limits j.s).2.2.2.2
    have wait := (limits j.s).2.2.1
    norm_num
    rw [← NNReal.coe_le_coe] at rate low
    rw [← NNReal.coe_lt_coe] at wait ⊢
    push_cast at rate low wait ⊢
    linarith only [low,rate,wait]
  have present : j.present y t := ((Assembly.receiver.design g).present _ _).mpr alive.1
  exact Cradle.Splice.young j init (by omega) clear early present alive


theorem ownerLag (init : j.startBirth) {x y : ℤ} {dateOf : Time}
    (clear : deepPast j.s j.L j.h x dateOf)
    (live : (j.data x dateOf).kind = .member)
    (stamp : 2*j.s.high ≤ dateOf → dateOf ≤ 2*j.s.high+reachSpan j.s →
      belonging j.A y x dateOf) :
    1200*(j.s.Q:Time)*j.s.high < dateOf := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have funds := Gap15.affordable room
  have paid := funds.cover
  unfold lossJ budgetJ at paid
  rw [show attribUnits = 846302829 by decide] at paid
  have size := (stages j.s).1
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  by_contra! early
  have span : dateOf ≤ reachSpan j.s := early.trans (by
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)
  have nonmember (y : ℤ) (near : 25*|y-x| ≤ (j.s.next.B:ℤ)) (w : Time)
      (date : w ≤ dateOf) (low : w ≤ 4*j.s.high) :
      (j.data y w).kind ≠ .member := by
    intro yes
    have germ := youngAtDate init clear span near date low (by rw [yes];decide)
    exact Kind.noConfusion (yes.symm.trans germ.1)
  have floor : 4*j.s.high < dateOf := by
    by_contra! l
    exact nonmember (x) (by rw [sub_self,abs_zero,mul_zero];omega) _ le_rfl l live
  have first : 2*j.s.high ≤ dateOf := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor.le
  have g₀ : Search j.s j.L j.h (x) (2*j.s.high) dateOf :=
    ⟨clear,le_rfl,span.trans le_add_self⟩
  have stamped := stamp first g₀.span
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground clear g₀.old g₀.span
  obtain ⟨k,old⟩ := rooted (j.protocol funds) j.clearClock j.orders scan stamped first g₀.span
  have near := k.inside g₀.span
  have root := (scan k.old.x near).short k.dates.2
  by_cases soon : k.old.t ≤ 4*j.s.high
  · exact nonmember _ near _ k.dates.2 soon k.mem.2
  have later := (not_le.mp soon).le
  have past : 2*j.s.high+j.s.high < 4*j.s.high := by rify at pos ⊢;linarith
  have h := initial_segment root (j.table funds) old k.mem past later
  have seen := j.see g₀ near (t:=4*j.s.high) (le_self_add.trans past.le) floor.le
  have live := h.2.2 (4*j.s.high) ⟨le_rfl,later⟩
  have age := (youngAtDate init clear span near floor.le le_rfl live).2
  obtain ⟨calls⟩ := h.history root past le_rfl seen (k.dates.2.trans g₀.span)
  have price := calls.old (j.table funds) (nonmember _ near _ floor.le le_rfl) k.mem.2
  change j.s.U-1 ≤ (j.data k.old.x (4*j.s.high)).core.val.age.val + calls.n at price
  have count : calls.n ≤ 15000000*j.s.Q := calls.charges
  omega


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

