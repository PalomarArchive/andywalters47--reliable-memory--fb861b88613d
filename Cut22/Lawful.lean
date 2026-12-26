module

public import Cut22.Projection

@[expose] public section

namespace Gacs.Paper.Contested
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

variable {p : Design} {d : ℝ} {j : Stage p d} {z i : ℤ} {a N n u v w r : ℕ} {c : Bool}

namespace StripOn
variable (s : StripOn j z a N n c)


theorem wait_bound (ord : u ≤ w) (last : w ≤ N)
    (all : ∀ t, u ≤ t → t ≤ w → s.live t i ∧ ¬s.marked t i ∧
      ¬((i < 109-1 → s.bond t i ∧ s.price t (i+1) ≤ s.price t i) ∧
        (0 < i → s.bond t (i-1) ∧ s.price t (i-1) ≤ s.price t i))) :
    w ≤ u + 3200007*highN j.s := by
  have inside := (all u le_rfl ord).1.1
  have both := s.internal inside
  have zone := s.zone inside
  have := s.win.waits (k := s.ix i) (b := warmup j+u) (c := warmup j+w)
    (by omega) (by omega) (by omega) (by omega) (by omega) fun t l h => by
      obtain ⟨t,rfl⟩ : ∃ k, t = warmup j+k := ⟨t-warmup j,by omega⟩
      obtain ⟨x,y,f⟩ := all t (by omega) (by omega)
      refine ⟨x.2,fun m => y ⟨inside,x.2,m⟩,fun physical => f ?_⟩
      rw [s.price_eq inside,lev_on x.2]
      constructor
      · intro b
        obtain ⟨lk,ld⟩ := physical true both.2
        refine ⟨⟨by omega,lk⟩,le_trans (s.price_le (by omega : 0 ≤ i+1 ∧ i+1 < 109) t) ?_⟩
        rw [s.up]; exact ld
      intro b
      obtain ⟨lk,ld⟩ := physical false both.1
      refine ⟨⟨by omega,by rw [s.down];exact lk⟩,le_trans (s.price_le (by omega : 0 ≤ i-1 ∧ i-1 < 109) t) ?_⟩
      rw [s.down]; exact ld
  omega

theorem fall_bound (ord : u ≤ w) (last : w ≤ N)
    (all : ∀ t, u ≤ t → t ≤ w → s.live t i ∧ s.marked t i ∧
      ((i < 109-1 ∧ ¬s.bond t i) ∨ (0 < i ∧ ¬s.bond t (i-1)))) :
    w ≤ u+6000*highN j.s := by
  have inside := (all u le_rfl ord).1.1
  have both := s.internal inside
  have zone := s.zone inside
  have := s.win.falls (k := s.ix i) (b := warmup j+u) (c := warmup j+w)
    (by omega) (by omega) (by omega) (by omega) fun t l h => by
      obtain ⟨t,rfl⟩ : ∃ k, t = warmup j+k := ⟨t-warmup j,by omega⟩
      obtain ⟨x,y,f⟩ := all t (by omega) (by omega)
      refine ⟨x.2,y.2.2,?_⟩
      rcases f with ⟨b,openR⟩|⟨b,openL⟩
      · exact ⟨true,both.2,fun t => openR ⟨by omega,t⟩⟩
      exact ⟨false,both.1,fun t => openL ⟨by omega,by rw [s.down];exact t⟩⟩
  omega

/-- No physical partner is required beyond the retained row. A birth still
has its real donor and the real rear pitch within that row. -/
def lawful : Erosion.Life 109 (lagN j.s) (lowN j.s) (highN j.s)
    (3200007*highN j.s) (6000*highN j.s) N where
  on := s.live
  lev := s.price
  mark := s.marked
  touch := s.bond
  call := s.step
  side := s.fromWest
  pos := lag_pos j.s
  slack := lag_slack j.s
  wide := lag_high j.s
  first h := h.1.1
  last h := h.1.2
  small h := (s.price_le h.1 _).trans (load_top ..)
  tight := s.both
  lasts _ := s.linked_next
  long h := by have := h.2.call.spread.1; omega
  short h := by have := h.2.call.spread.2.1; omega
  inside h := ⟨h.2.start,h.2.stop⟩
  apart {i u w u' w'} x y h := by
    have zone := s.zone x.1
    have low := x.2.low
    have hi := x.2.high
    have stop := y.2.stop
    have := s.win.apart (by omega) (by omega) (by omega) x.2.call y.2.call (by omega) (by omega)
      (y.2.touched.imp And.left And.left)
    omega
  same x y := by have := x.2.least _ y.2.call; have := y.2.least _ x.2.call; omega
  held {i u w v} x l h := s.unchanged x.1 (x.2.call.spread.2.2.1 (warmup j+v) (by omega) (by omega))
  change := s.idle
  loads := s.pay
  clean := s.washed
  dead := s.died
  born := s.born
  waits _ := s.wait_bound
  falls _ := s.fall_bound

include s

/-- At either orientation the permanently empty pitch is the final column
after at most one reflection of the serialized row. -/
theorem cleared (late : 370000000004*highN j.s ≤ r) (last : r ≤ N) (lo : 0 ≤ i) (hi : i < 109) :
    ¬claim j z (clippedLeft n c+i) (date a (warmup j+r)) := by
  intro atSite
  have seen : s.lawful.on r i := ⟨⟨lo,hi⟩,atSite⟩
  cases c
  · have empty (t : ℕ) (h : t ≤ N) : ¬s.lawful.flip.on t (109-1) := by
      intro x
      have present : s.live t (109-1-(109-1)) := x
      apply s.blank (warmup j+t) (by omega)
      have q := present.2
      simpa only [ix,clippedLeft,Bool.false_eq_true,ite_false,sub_self,add_zero] using q
    apply s.lawful.flip.pinned rfl empty le_rfl le_rfl late last (109-1-i)
    change s.lawful.on r (109-1-(109-1-i))
    rwa [show (109:ℤ)-1-(109-1-i) = i by ring]
  have empty (t : ℕ) (h : t ≤ N) : ¬s.lawful.on t (109-1) := by
    intro x
    have present : s.live t (109-1) := x
    apply s.blank (warmup j+t) (by omega)
    have q := present.2
    rwa [show s.ix (109-1) = n by unfold ix clippedLeft;rw [ite_eq_left rfl];omega] at q
  exact s.lawful.pinned rfl empty le_rfl le_rfl late last i seen

end StripOn
end
end Gacs.Paper.Contested
