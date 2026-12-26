module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageSame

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

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-- The death register must already be armed one dwell before a
terminal sample. This includes the two clipped end intervals. -/
theorem armedAt (r : MemberRun j.A x a c)
    (av : a ≤ v) (vc : v ≤ c) (uc : u ≤ c) (short : u ≤ v+j.s.high)
    (due : j.dieLeft x u = 1) (fixed : ∀ z ∈ Set.Icc u c, j.h x z = j.h x u) :
    (j.cell (j.h x v)).2.death.dying = true := by
  have low : j.dieLeft x v ≤ 132 := by
    rcases le_total u v with h|h
    · unfold dieLeft at *
      change Fourteen.left (j.cell (j.h x v)).2.death ≤ _
      rw [fixed _ ⟨h,vc⟩]
      change Fourteen.left (j.cell (j.h x u)).2.death = 1 at due
      rw [due]
      decide
    have t := two_reserves (r.during av h uc)
      (short.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))
    omega
  unfold dieLeft Fourteen.left at low
  have cost : Twelve.p₁ = 132 := rfl
  change (j.cell (j.A.h x v)).2.death.dying = true
  split_ifs at low <;> first | assumption | omega

/-- In the last dwell before a killed member leaves, an eventual
link already held at its last sample. This uses the physical pulse
eligibility and the two separate physical sample times. -/
theorem lastRead : LastRead := by
  intro g j x D a u c left right warm uc _ due held met
  have au := le_self_add.trans warm
  by_contra gap
  let P (m : j.L.S) := (markedData (j.cell m).2).age = (j.markAt x u).age
  have late : ¬P (j.h x c) := fun h =>
    gap (sameContact left right au uc.le met h (held _ ⟨uc.le,le_rfl⟩))
  obtain ⟨t,ut,tc,sw,diff,old⟩ := firstExit j.ground.regular.right
    j.ground.regular.finite (x:=x) (P:=P) uc.le rfl late
  obtain ⟨v,read,live⟩ := outgoing (j:=j) ut
    (left.tests t ⟨au.trans ut.le,tc⟩) sw
    (fun _ h => left.live _ ⟨au.trans h.1,h.2.le.trans tc⟩)
  have start : a+41*j.s.high+2*j.s.high ≤ v := by
    suffices a+41*j.s.high+2*j.s.high+j.s.high ≤ v+j.s.high from le_of_add_le_add_right this
    calc
      _ ≤ a+50*j.s.high := by
        rw [add_assoc,add_assoc,←add_one_mul,←add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      _ ≤ _ := warm.trans (ut.trans read.short).le
  have av' := le_self_add.trans start
  have av := le_self_add.trans av'
  have vc := read.before.le.trans tc
  have prior (z : Time) (az : a+41*j.s.high ≤ z) (zt : z < t) : ¬j.contact x D z := by
    intro contact
    rcases le_total z u with k|k
    · exact gap (Lasting.permanent (Sprout.funds j) (left.during le_rfl au uc.le)
        (right.during le_rfl au uc.le) az k contact)
    have az' := au.trans k
    have zc := zt.le.trans tc
    exact gap (sameContact (left.during le_rfl az' zc) (right.during le_rfl az' zc)
      au k contact (old z k zt) (held z ⟨k,zc⟩))
  have test := left.tests v ⟨av,vc⟩
  obtain ⟨w,aw,wv,back,call⟩ := (left.during le_rfl av vc).latest
    ((add_le_add_left le_self_add _).trans start)
  have awake := Lasting.marked_read j.memberUpdates call live
    (Lasting.frame (Sprout.funds j) left right aw (wv.le.trans vc) le_rfl met)
    (prior w (le_of_add_le_add_right (start.trans back.le)) (wv.trans read.before))
  obtain ⟨_,peer⟩ := j.contact_at live (right.live _ ⟨av,vc⟩) test
  change (j.readControl x v).side D = _ at peer
  have refuse : ¬siblings (Control.cells (j.readControl x v)).center
      ((Control.cells (j.readControl x v)).side D) D := by
    change ¬siblings (j.occupant x v) ((j.readControl x v).side D).2.repair.toCell D
    rw [peer]
    exact prior v av' read.before
  have arm := armedAt right av vc uc.le (ut.trans read.short).le due held
  have eq := keepAge (j.physical (atTime j.h v) x _ read.called) live
    (left.live _ ⟨au.trans ut.le,tc⟩) awake refuse (by
      change ((j.readControl x v).side D).2.death.dying = true
      rw [peer]; exact arm)
  have k := old (max v u) (le_max_right _ _) (max_lt read.before ut)
  unfold P at k
  rw [read.held _ (le_max_left v u) (max_lt read.before ut)] at k
  exact diff (eq.trans k)

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

