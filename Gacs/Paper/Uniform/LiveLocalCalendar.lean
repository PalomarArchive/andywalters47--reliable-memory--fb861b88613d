module

public import Gacs.Paper.Uniform.LiveLocalInitial

/-! §19.11. The actual first packet of Process. Refresh
reads its own packet after the idle 100Q. Update first copies
the received left packet and then reads its own at 40Q. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}



def firstAge (s : Level) (b : Bool) := if b then 40*s.Q else 100*s.Q
def firstTarget (b : Bool) := if b then Slot.toUpdate 1 else Slot.refresh
def firstSlot (s : Level) (b : Bool) := if b then span s else 0
def beginAt (y : Wave.Triple s) := s.next.process + firstAge s.next (updateMode y)

def prior (s : Level) (b : Bool) (t : ℕ) :=
  if b then transferPair s (Slot.received false) (Slot.toUpdate 0) 0 0 (span s) t else none

theorem priorDestination (b : Bool) {l : Leg} (e : prior s b t = some l) :
    ∃ u, u < 60 ∧ l.route.dst.place = .bank u := by
  unfold prior transferPair transferOne Copy.run at e
  dsimp only at e
  simp only [Copy.route,Copy.direct,lane,Place.w,beq_self_eq_true,
    Bool.and_true,Bool.or_true,↓reduceIte] at e
  split_ifs at e <;> try contradiction
  cases e
  refine ⟨_,?_,rfl⟩
  cases decide (20*s.Q ≤ t) <;> decide

theorem firstFits (s : Level) (u : Bool) : Fits s 0 (firstTarget u) (firstSlot s u) := by
  have a : 3*span s ≤ s.Q := Fabric.three_windows s
  exact ⟨many s,by cases u <;> decide,by cases u <;> decide,by unfold firstSlot;split <;> omega⟩

theorem lengthRepair (v : Visit) : 160*v.s.Q ≤ v.refreshCost := by
  have e : 60*v.s.Q ≤ v.cycle true := by unfold Visit.cycle;omega
  have b : v.cycle true ≤ v.s.next.P * v.cycle true :=
    Nat.le_mul_of_pos_left _ (many v.s)
  unfold Visit.refreshCost
  omega

theorem lengthBase (v : Visit) (b : calendarFee v.setup ≤ v.s.plan.R) :
    v.s.process+160*v.s.Q < v.s.growing := by
  have t := v.inTime b
  have l := lengthRepair v
  have q := (stages v.s).1
  unfold Visit.total at t
  omega

theorem firstRepair (v : Visit) (u : Bool) (e : t < 60*v.s.Q) :
    v.repair u (firstAge v.s u + t) =
    Live.copy (spread v.s 0 (firstTarget u) (firstSlot v.s u) t false) := by
  cases u with
  | true =>
    have g : 40*v.s.Q+t < 100*v.s.Q := by omega
    simp only [firstAge,firstTarget,firstSlot,Visit.repair,↓reduceIte,g,Visit.putFirst,
      ite_eq_right (not_lt.mpr (Nat.le_add_right (40*v.s.Q) t)),Nat.add_sub_cancel_left]
  | false =>
    have a : t < v.cycle true := by unfold Visit.cycle;omega
    have b : t < v.cycle false := by unfold Visit.cycle;omega
    have p : 0 < v.s.next.P := many _
    simp only [firstAge,firstTarget,firstSlot,Visit.repair,Bool.false_eq_true,
      ite_eq_right (not_lt.mpr (Nat.le_add_right (100*v.s.Q) t)),↓reduceIte,
      Nat.add_sub_cancel_left,Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,
      ite_eq_right (not_or.mpr ⟨p.not_ge,b.not_ge⟩),Visit.onePacket,e]

theorem priorRepair (v : Visit) (u : Bool) (e : t < firstAge v.s u) :
    v.repair u t = Live.copy (prior v.s u t) := by
  have a : t < 100*v.s.Q := by unfold firstAge at e;split at e <;> omega
  unfold prior
  rw [Visit.repair,ite_eq_left a]
  cases u
  · rfl
  rw [Visit.putFirst,ite_eq_left (show t < 40*v.s.Q from e)]
  rfl

variable {y : Wave.Triple s} (b : Funded v (task y))
include b

theorem initialAges (t : ℕ) (limit : t ≤ 160*s.next.Q) :
    active s.next (s.next.process+t) := by
  have a : s.next.process+160*s.next.Q < s.next.growing :=
    lengthBase (Visit.mk s.next 0 p.setup) b.ready
  exact ⟨by omega,by omega⟩

theorem priorJobs : Interval v y s.next.process (firstAge s.next (updateMode y))
    (prior s.next (updateMode y)) := by
  have l : firstAge s.next (updateMode y) ≤ 100*s.next.Q := by unfold firstAge;split <;> omega
  refine ⟨initialAges b 0 (by omega),initialAges b _ (by omega),?_⟩
  intro t g i _
  let u := Visit.mk s.next i p.setup
  have e : t < u.refreshCost := by
    have a : 160*s.next.Q ≤ u.refreshCost := lengthRepair u
    omega
  simp only [issuedAt,Nat.add_sub_cancel_left,workJob]
  exact (ite_eq_left e).trans (priorRepair u _ g)

theorem firstJobs : Interval v y (beginAt y) (60*s.next.Q)
    (fun t => spread s.next 0 (firstTarget (updateMode y)) (firstSlot s.next (updateMode y)) t false) := by
  have l : firstAge s.next (updateMode y) ≤ 100*s.next.Q := by unfold firstAge;split <;> omega
  unfold beginAt
  refine ⟨initialAges b _ (by omega),by rw [Nat.add_assoc];exact initialAges b _ (by omega),?_⟩
  intro t g i _
  let u := Visit.mk s.next i p.setup
  have e : firstAge s.next (updateMode y)+t < u.refreshCost := by
    have a : 160*s.next.Q ≤ u.refreshCost := lengthRepair u
    omega
  simp only [issuedAt,Nat.add_assoc,Nat.add_sub_cancel_left,workJob]
  exact (ite_eq_left e).trans (firstRepair u _ g)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

