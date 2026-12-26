module

public import Gacs.Paper.S17.Relight.HoldAge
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

/-! §17.2. Supply the exterior hypothesis with the held row in the rising service. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Up to the attempted loss, every live letter in the outer
corridor must coincide with the held regular pitch below it.
This applies to all integer bases, not just aligned members. -/
theorem held_border (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r) (last : t ≤ v+60000000*j.s.high) (seen : e.exterior r a t) :
    Seventeen.Fence.border j.A (e.opening r) e.y 45 (v+22*j.s.high) t := by
  intro x loc outside z date wrong
  obtain ⟨k,on,away,l,h⟩ := align_floor (near_inside left right loc) outside
  have early : a ≤ z := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans date.1)))
  have held := q.standing_life cover ⟨on,away⟩ ⟨early,date.2.trans (last.trans q.room.le)⟩
    (fun i g w d => seen i g w ⟨d.1,d.2.trans date.2⟩)
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) z)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live z ⟨early,le_rfl⟩];trivial
  have room := j.ground.regular.legal z _ _ (j.ground.letters _ live).1
    (j.ground.letters _ wrong.1).1
  dsimp only at room
  change x < Nineteen.place j.s e.y k+j.A.M.B at h
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f on held
  apply wrong.2
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) z).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]



/-- Retention requires a true survival test only for members inside
the opening and the two exterior faces. Interior address errors,
including ones just created, are charged against Purge. -/
theorem held_outside (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r)
    {u : Time} (later : v ≤ u)
    (last : t ≤ v+60000000*j.s.high) (seen : e.exterior r a t)
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ t → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ t → member j.A (Seventeen.baseAt j.A e.y n) h) :
    Retained j.A e.y (purged j.A u) t := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have early : v+22*j.s.high+5632*j.A.M.P.upper ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  constructor
  · intro n on c start stop live h ch ht
    by_cases out : n < r.L ∨ r.R ≤ n
    · exact seen _ ⟨on,out⟩ h ⟨lo.trans (start.trans ch),ht⟩
    exact inside n (by omega) (by omega) c start stop live h ch ht
  intro n on h start ht live
  by_cases out : n < r.L ∨ r.R ≤ n
  · exact q.still_at f on (q.standing_life cover ⟨on,out⟩
      ⟨lo.trans start,ht.trans (last.trans q.room.le)⟩
      (fun z g c d => seen z g c ⟨d.1,d.2.trans ht⟩))
  have F := q.fence f left right cover
  have border := q.held_border f left right cover last seen
  exact (F.through last).indexed (.inr border) (actualPurge j)
    (Seventeen.Fence.near_charged (f:=j.fields) (by decide)
      (Seventeen.baseAt j.A e.y n) (in_opening (by omega) (by omega))
      (by simp) h) (early.trans start) ht live

end RecoveryWindow.Urgent
namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}

/-- After clearance, only actual loss can interrupt the two advancing fronts. -/
theorem secure_life (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Lane r) (later : v+45490*j.s.high ≤ u)
    (room : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.exterior r a t) (held : Chain.stays j e.y r (purged j.A u) t) :
    StripOn j e.y r (purged j.A u) t := by
  have start : v ≤ u := le_self_add.trans later
  refine ⟨watch q.hit q.room start last,
    q.held_outside f shape.l shape.h shape.cover start last seen held,?_,?_⟩
  · have lo : a ≤ purged j.A u := le_self_add.trans
      (q.land.near.le.trans (q.land.drySide.le.trans (start.trans le_self_add)))
    exact fun k on out => seen k ⟨on,out⟩ _ ⟨lo,room⟩
  intro k _ kr z c₀ c₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside)
      ⟨begin₀.trans c₀,c₁.trans last⟩ other live)

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
