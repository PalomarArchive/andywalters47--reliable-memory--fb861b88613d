module

public import Bind22.AgeOwnA
public import Middle22.ElderParts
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

/-! The load of an own member before dawn, from the control rules. One live-to-live call either keeps the load or
clears it to 0, and it clears exactly when the release timer stands at 1 and the call sees neither an open side nor a
higher load. So along a member life the load is the first load or 0. A newborn carries the load of its donor at the
read plus one, up to dusk55. A donor far from the centre lies on the side of the centre. -/

@[expose] public section

namespace Gacs.Paper.Gap15
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {m : ℕ}

/-- The load written by one live-to-live call. -/
theorem clear_rule (u : Ten.Input (Repair s)) (delay : Counter markDelay) (w : Counter m) :
    (clearStep u delay w).1 =
      if (¬anyExposed u ∧ ¬Fourteen.higher u) ∧ w.val = 1 then 0 else u.center.healing := by
  unfold clearStep
  dsimp only
  by_cases g : ¬anyExposed u ∧ ¬Fourteen.higher u
  · rw [decide_eq_true g]
    by_cases o : w.val = 1
    · rw [(fires w).mpr o,ite_eq_left rfl,ite_eq_left ⟨g,o⟩]
    · have off : (waitStep true w).1 = false := Bool.eq_false_iff.mpr (fun h => o ((fires w).mp h))
      rw [off,ite_eq_right Bool.false_ne_true,ite_eq_right (fun h => o h.2)]
  · rw [decide_eq_false g]
    have off : (waitStep false w).1 = false := by simp [waitStep]
    rw [off,ite_eq_right Bool.false_ne_true,ite_eq_right (fun h => g h.1)]

/-- The release timer after one live-to-live call: reloaded unless the call sees neither an open side nor a higher
load and the timer stands above 1. -/
theorem clear_timer (u : Ten.Input (Repair s)) (delay : Counter markDelay) (w : Counter m) :
    (clearStep u delay w).2.2.2 =
      if (¬anyExposed u ∧ ¬Fourteen.higher u) ∧ 1 < w.val then ⟨w.val-1,by have := w.isLt; omega⟩
      else loaded m := by
  unfold clearStep
  dsimp only
  by_cases g : ¬anyExposed u ∧ ¬Fourteen.higher u
  · rw [decide_eq_true g]
    by_cases o : 1 < w.val
    · rw [ite_eq_left ⟨g,o⟩]
      have h₀ : w.val ≠ 0 := by omega
      have h₁ : w.val ≠ 1 := by omega
      simp [waitStep,h₀,h₁]
    · rw [ite_eq_right (fun h => o h.2)]
      have : w.val = 0 ∨ w.val = 1 := by omega
      rcases this with h|h <;> simp [waitStep,h]
  · rw [decide_eq_false g,ite_eq_right (fun h => g h.1)]
    simp [waitStep]
end
end Gacs.Paper.Gap15

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section
open Fifteen (Scene Ground atCell)
open Gap15 (Fields Protocol ClearClock Ingress near loadAt producedAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {u v t : Time} {f : Gap15.Fields A} {q : ℕ} {j : Bool}

/-- Along a member life the load is the first load, or 0. -/
theorem MemberRun.kept_or_cleared (h : MemberRun A x u t) (c : ClearClock f q) :
    loadAt f ⟨x,t⟩ = loadAt f ⟨x,u⟩ ∨ loadAt f ⟨x,t⟩ = 0 := by
  by_contra h₀
  obtain ⟨b,d,l,g,p,m⟩ := firstExit h.ground.regular.right h.ground.regular.finite
    (x:=x) (a:=u) (t:=t)
    (P:=fun z => (f.repair z).healing.val = loadAt f ⟨x,u⟩ ∨ (f.repair z).healing.val = 0)
    h.first (.inl rfl) h₀
  obtain ⟨a,w,y,_⟩ := prior h.ground.regular.finite (zero_le.trans_lt d) g
  have e := max_lt d y.1
  have eq := throughout h.ground.regular.right y (le_max_right u a) e
  have low := m _ (le_max_left u a) e
  have v₀ := h.active ⟨le_max_left u a,e.le.trans l⟩
  rw [eq] at low v₀
  have z := permitted h.ground.tests h.ground.regular.right h.ground.regular.finite w y
    (h.ground.letters _ v₀).1 (arm_self A.M (h.tests b ⟨d.le,l⟩))
  obtain ⟨i,i₀,v₁⟩ := prior_legal h.ground.regular.right y z
  obtain ⟨i',c₀,_,e₀⟩ := c.update i _ v₁ (by rw [f.actor,i₀]; exact v₀)
    (by rw [f.actor]; exact h.active ⟨d.le,l⟩)
  have k := congrArg Prod.fst e₀
  simp only [Gap15.clearStep,i₀] at k
  apply p
  rw [←k]
  split
  · exact .inr rfl
  change (f.repair i'.center).healing.val = _ ∨ (f.repair i'.center).healing.val = 0
  rw [c₀,i₀]; exact low

/-- A donor more than 21 addresses from the centre lies on the side of the centre: its address is at most the centre
if it is the right neighbour of the newborn, at least the centre if it is the left one. -/
theorem canGive_towards {y : Repair s} (h : canGive y j) (far : (delta:ℤ) < |y.toCell.addr.val-center s|) :
    towards j y.toCell :=
  h.2.2.1.resolve_right (not_le.mpr far)
end
end Gacs.Paper.Seventeen

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- The address of an own member is its pitch. -/
theorem own_addr (own : e.Own_w k t) : (spot j (Seventeen.baseAt j.A e.y k) t).addr.val = (k:ℤ) := by
  obtain ⟨mem,ix⟩ := own_iff_w.mp own
  have pl := member_place (legal_spot j (Seventeen.baseAt j.A e.y k) t) mem
  change place (spot j (Seventeen.baseAt j.A e.y k) t) = k at ix
  rw [←pl.2.2,ix]

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q

/-- (b) While a member of the row stands, from 24 dwells after the strike, its load is the first load or 0. -/
theorem Urgent.load_kept_or_cleared (on : k < j.s.Q) (lo : v+24*j.s.high ≤ a) (at' : a ≤ t)
    (hi : t ≤ v+60000000*j.s.high) (stay : ∀ z ∈ Set.Icc a t, member j.A (Seventeen.baseAt j.A e.y k) z) :
    e.heft k t = e.heft k a ∨ e.heft k t = 0 := by
  have test := first_tests q.hit q.room on hi
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) a t :=
    ⟨j.ground,at',stay,fun w h => test.check (.inl rfl) ((stride (by norm_num) v).trans (lo.trans h.1)) h.2⟩
  exact run.kept_or_cleared j.clearClock

/-- The load of a standing member does not rise. -/
theorem Urgent.load_falls (on : k < j.s.Q) (lo : v+24*j.s.high ≤ a) (at' : a ≤ t)
    (hi : t ≤ v+60000000*j.s.high) (stay : ∀ z ∈ Set.Icc a t, member j.A (Seventeen.baseAt j.A e.y k) z) :
    e.heft k t ≤ e.heft k a := by
  rcases q.load_kept_or_cleared on lo at' hi stay with h|h
  · exact h.le
  exact h.le.trans (Nat.zero_le _)

include f

/-- (a) An own newborn of the row, born at x from 26 dwells after the strike on, has an own donor beside it inside
the row, and while it stands, up to dusk55, its load is the load of the donor at the read plus one. -/
theorem Urgent.own_birth_load (on : k < j.s.Q) (early : v+26*j.s.high ≤ x) (td : t ≤ dusk55 j v)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x t) (own : e.Own_w k x) :
    onward j.s k dir ∧ e.Own_w (Support.walk dir k 1) u ∧ u < x ∧ x < u+j.s.high ∧
      e.heft k t = e.heft (Support.walk dir k 1) u+1 := by
  have dl : dusk55 j v ≤ v+60000000*j.s.high := stride (by norm_num) v
  have last : x ≤ v+60000000*j.s.high := (born.ordered.trans td).trans dl
  obtain ⟨off,don⟩ := q.own_donor_w f on early last born own
  have test := first_tests q.hit q.room on (td.trans dl)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) x t :=
    ⟨j.ground,born.ordered,born.held,fun w h => test.check (.inl rfl)
      ((stride (by norm_num) v).trans (early.trans h.1)) h.2⟩
  have near' : t ≤ x+((3090000:ℕ):Time)*j.s.high := by
    refine td.trans ?_
    unfold dusk55
    exact add_le_add (le_self_add.trans early) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have load := run.grant j.clearClock (j.protocol f) born.started born.born (window_release near')
  rw [beside_walk_w off] at load
  exact ⟨off,don,born.before,born.short,load⟩

/-- The donor of an own newborn at 22 pitches or more to the right of the centre is its left neighbour. -/
theorem Urgent.own_donor_right (on : k < j.s.Q) (early : v+26*j.s.high ≤ x) (last : x ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own_w k x) (far : j.s.Q+44 ≤ 2*k) :
    dir = false := by
  obtain ⟨off,don⟩ := q.own_donor_w f on early last born own
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,born.ordered⟩
  obtain ⟨-,-,can,-,-⟩ := born.born.issued new (j.protocol f).heal
  rw [beside_walk_w off] at can
  have ad := own_addr don
  change (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).toCell.addr.val = _ at ad
  by_contra ne
  obtain rfl : dir = true := by cases dir <;> simp_all
  have way := canGive_towards can (by
    rw [ad]
    show ((21:ℕ):ℤ) < |((Support.walk true k 1:ℕ):ℤ)-(j.s.Q:ℤ)/2|
    simp only [Support.walk,ite_true]
    rw [lt_abs]
    left
    push_cast
    omega)
  have way' : (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk true k 1)) u)).toCell.addr.val ≤
      (j.s.Q:ℤ)/2 := way
  rw [ad] at way'
  simp only [Support.walk,ite_true] at way'
  push_cast at way'
  omega

/-- The donor of an own newborn at 22 pitches or more to the left of the centre is its right neighbour. -/
theorem Urgent.own_donor_left (on : k < j.s.Q) (early : v+26*j.s.high ≤ x) (last : x ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own_w k x) (far : 2*k+44 ≤ j.s.Q) :
    dir = true := by
  obtain ⟨off,don⟩ := q.own_donor_w f on early last born own
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,born.ordered⟩
  obtain ⟨-,-,can,-,-⟩ := born.born.issued new (j.protocol f).heal
  rw [beside_walk_w off] at can
  have ad := own_addr don
  change (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).toCell.addr.val = _ at ad
  by_contra ne
  obtain rfl : dir = false := by cases dir <;> simp_all
  have k₀ : 0 < k := by simpa [onward] using off
  have way := canGive_towards can (by
    rw [ad]
    show ((21:ℕ):ℤ) < |((Support.walk false k 1:ℕ):ℤ)-(j.s.Q:ℤ)/2|
    simp only [Support.walk,Bool.false_eq_true,ite_false]
    rw [lt_abs]
    right
    push_cast
    omega)
  have way' : (j.s.Q:ℤ)/2 ≤
      (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk false k 1)) u)).toCell.addr.val := way
  rw [ad] at way'
  simp only [Support.walk,Bool.false_eq_true,ite_false] at way'
  omega
end

/-- (c) for a pitch that is not sore: with the strike late after the capture, an original member has load 0 while it
stands. -/
theorem Urgent.mild_zero (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (late : e.u+800000000020*j.s.high ≤ v) (on : k < j.s.Q) (ok : ¬e.sore k) (bt : b ≤ t)
    (hi : t ≤ v+60000000*j.s.high) (stay : ∀ z ∈ Set.Icc b t, member j.A (Seventeen.baseAt j.A e.y k) z) :
    e.heft k t = 0 := by
  obtain ⟨u,dates⟩ := q.paid_dates f init big
  have clear := q.mild f dates on ok
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have ub : u ≤ b := le_self_add.trans (le_self_add.trans dates.stop)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) b t :=
    ⟨j.ground,bt,stay,fun w h => (clear.test j (x:=Nineteen.place j.s e.y k) dates.begun (by simp)
      ((ub.trans h.1).trans_lt (lt_add_of_pos_right _ pos)) (h.2.trans hi)).2⟩
  have zero := (e.pre_reset_whole q.land q.prefixRow late on ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1
  exact Nat.eq_zero_of_le_zero ((run.falls j.clearClock).trans zero.le)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
