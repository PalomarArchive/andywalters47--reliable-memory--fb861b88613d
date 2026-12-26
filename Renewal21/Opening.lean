module

public import Renewal21.Retirement
public import Dry21.Pair
public import Gacs.Paper.Frontier.WorkBandRise

/-! §§19.5, 20.2. Start from the settled dwells of any earlier capture.
An open run is full. Otherwise the first late reading gives a paid Stretch,
with retirement excluded using settlement at the final query alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15 WorkBand

structure DryAnchor (o : ℤ) (a u v : Time) : Prop where
  dry : j.clearBand o a v
  early : clockDate j.s a 56000010 ≤ u
  before : u < v
  first : captures j.r j.h o u
  ban : ∀ t ∈ Set.Ioc u v, ¬j.physicalConversion o t
  low : settled j.r j.h o v

namespace DryAnchor
variable {j : Stage p e} (anchor : j.DryAnchor o a u v)
include anchor

theorem restart (uw : u ≤ w) (wv : w < v) (stamp : captures j.r j.h o w) :
    j.DryAnchor o a w v :=
  ⟨anchor.dry,anchor.early.trans uw,wv,stamp,
    fun t h => anchor.ban t ⟨uw.trans_lt h.1,h.2⟩,anchor.low⟩

set_option exponentiation.threshold 6000 in
theorem open_or_late (room : Lift21.wideEnough ≤ j.s.plan.R) (f : funded j.s)
    (ut : u ≤ t) (tv : t ≤ v) :
    Nineteen.cohort j.r j.h o t ∨
    ∃ lo hi, u < hi ∧ hi ≤ t ∧ j.clearBand o lo v ∧
      lo+(lead j.s:Time)*j.s.high ≤ hi ∧
      Stretch j o lo hi (j.s.Q/2) ∧ ¬Doom.agreed j o hi := by
  have start : a+3*j.s.high ≤ u := by
    simpa only [clockDate,Nat.cast_ofNat] using
      (clockDate_mono j.s a (by decide : 3 ≤ 56000010)).trans anchor.early
  obtain ⟨d,eq⟩ := exists_add_of_le start
  let lo := a+j.s.high+d
  have date : lo+2*j.s.high = u := by
    unfold lo
    rw [eq]
    ring
  have prior : lo ≤ u := le_self_add.trans date.le
  have clear : j.clearBand o lo v :=
    fun y h t l r => anchor.dry y h t ((le_self_add.trans le_self_add).trans_lt l) r
  have small (t : Time) (l : lo ≤ t) (r : t ≤ u) :=
    anchor.first.2.1 t r (date.ge.trans (add_le_add_left l _))
  have space := split_room _ room
  have q := (stages j.s).1
  have early (t : Time) (l : lo ≤ t) (r : t ≤ u) : j.openAge o (j.s.Q/2) t := by
    have bound := (small t l r).2
    change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold openAge
    unfold newRange at space
    omega
  have body (hi : Time) (l : lo ≤ hi) (h : hi ≤ t)
      (before : ∀ z ∈ Set.Ico lo hi, j.belowAt o (j.s.Q/2) z) :
      j.BodyStrip o lo hi (j.s.Q/2) := by
    apply j.body_warm_gate f (u:=a) _ le_self_add l
    · exact ⟨by omega,by omega,fun t ht cold =>
        (small t ht.1 (cold.le.trans date.le)).1,before⟩
    exact fun y g z l r => anchor.dry y g z l
      (r.trans (add_le_add_left (h.trans tv) _))
  by_cases hit : ∃ z ∈ Set.Icc lo t, ¬j.belowAt o (j.s.Q/2) z
  case neg =>
    push Not at hit
    have run := body t (prior.trans ut) le_rfl (fun z h => hit z ⟨h.1,h.2.le⟩)
    exact .inl (run.rows t ⟨prior.trans ut,le_rfl⟩).cohort
  obtain ⟨hi,l,h,stop,before⟩ := j.find_high (early _ le_rfl prior) hit
  have next : u < hi := lt_of_not_ge fun r => stop (early hi l.le r).early
  have run := body hi l.le h before
  have one : lo+j.s.high ≤ u := by
    apply le_trans _ date.le
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have time := one.trans next.le
  have paid := run.reached time (early _ le_self_add one) stop
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  exact .inr ⟨lo,hi,next,h,clear,paid,
    ⟨run.localize,size,(small lo le_rfl prior).2.opening,time,stop⟩,
    Doom.cannot_retire room run.localize paid stop (j.outer_rim clear)
      (fun z hz => anchor.ban z ⟨next.trans hz.1,hz.2⟩) anchor.low (h.trans tv)⟩

end DryAnchor
end Stage
end
end Gacs.Paper.Frontier

