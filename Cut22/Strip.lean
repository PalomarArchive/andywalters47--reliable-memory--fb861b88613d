module

public import Cut22.Real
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

/-! The 109 retained pitches in increasing physical order, with a blank at one end.
The controller is read at its own coordinates throughout. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z i : ℤ} {a N n u v w r : ℕ} {c : Bool}

structure StripOn (j : Stage p d) (z : ℤ) (a N n : ℕ) (c : Bool) : Prop where
  large : 900000000000 ≤ j.s.Q
  band : if c then center j.s ≤ (n:ℤ)+21 ∧ (n:ℤ) ≤ center j.s+86
      else (n:ℤ) ≤ center j.s+21 ∧ center j.s ≤ (n:ℤ)+86
  win : Window j z a (warmup j+N) n
  blank : ∀ r ≤ warmup j+N, ¬claim j z n (date a r)

namespace StripOn
variable (s : StripOn j z a N n c)

def ix (_ : StripOn j z a N n c) (i : ℤ) := clippedLeft n c+i
def live (r : ℕ) (i : ℤ) := (0 ≤ i ∧ i < 109) ∧ claim j z (s.ix i) (date a (warmup j+r))
def price (r : ℕ) (i : ℤ) := if 0 ≤ i ∧ i < 109 then lev j z a (warmup j+r) (s.ix i) else 0
def marked (r : ℕ) (i : ℤ) := (0 ≤ i ∧ i < 109) ∧ mrk j z a (warmup j+r) (s.ix i)
def bond (r : ℕ) (i : ℤ) := (0 ≤ i ∧ i < 108) ∧ touch j z a (warmup j+r) (s.ix i)
def step (i : ℤ) (u w : ℕ) := (0 ≤ i ∧ i < 109) ∧ Acts j z a N (s.ix i) u w
def fromWest (w : ℕ) (i : ℤ) := (0 ≤ i ∧ i < 109) ∧ leftBirth j z a N w (s.ix i)

theorem zone (h : 0 ≤ i ∧ i < 109) : (n:ℤ)-304 ≤ s.ix i ∧ s.ix i ≤ (n:ℤ)+304 := by
  unfold ix clippedLeft
  split <;> omega

theorem internal (h : 0 ≤ i ∧ i < 109) : 0 < s.ix i ∧ s.ix i < j.s.Q-1 := by
  have size := s.large
  have band := s.band
  have lr := s.zone h
  unfold center at band
  split at band <;> omega

theorem up (i : ℤ) : s.ix (i+1) = s.ix i+1 := by unfold ix; ring
theorem down (i : ℤ) : s.ix (i-1) = s.ix i-1 := by unfold ix; ring
theorem back (i : ℤ) : s.ix (i-2) = s.ix i-2 := by unfold ix; ring

theorem price_eq (h : 0 ≤ i ∧ i < 109) (r : ℕ) :
    s.price r i = lev j z a (warmup j+r) (s.ix i) := ite_eq_left h

theorem price_le (h : 0 ≤ i ∧ i < 109) (r : ℕ) :
    s.price r i ≤ load j z a (warmup j+r) (s.ix i) := (s.price_eq h r).trans_le lev_le

theorem both (b : s.bond r i) : s.live r i ∧ s.live r (i+1) := by
  exact ⟨⟨by have := b.1; omega,b.2.1⟩,⟨by have := b.1; omega,by rw [s.up]; exact b.2.2.1⟩⟩

theorem linked_next (h : r < N) (b : s.bond r i) (x : s.live (r+1) i) (y : s.live (r+1) (i+1)) :
    s.bond (r+1) i := by
  have q := y.2
  rw [s.up] at q
  have zone := s.zone x.1
  refine ⟨b.1,x.2,q,s.win.contact_lasts (by omega) (claim_range x.2).1 (claim_range q).2
    (n := warmup j+r) (m := warmup j+(r+1)) (by unfold warmup;omega) (by omega) (by omega)
    (fun t l g => ?_) (fun t l g => ?_) b.2.2.2⟩
  · rcases (by omega : t = warmup j+r ∨ t = warmup j+(r+1)) with e|e <;> rw [e]
    exacts [b.2.1,x.2]
  · rcases (by omega : t = warmup j+r ∨ t = warmup j+(r+1)) with e|e <;> rw [e]
    exacts [b.2.2.1,q]

theorem unchanged (h : 0 ≤ i ∧ i < 109)
    (e : j.A.h (pt j z (s.ix i)) (date a (warmup j+v)) = j.A.h (pt j z (s.ix i)) (date a (warmup j+u))) :
    (s.live v i ↔ s.live u i) ∧ s.price v i = s.price u i ∧ (s.marked v i ↔ s.marked u i) := by
  obtain ⟨x,y,m⟩ := same_state e
  rw [s.price_eq h,s.price_eq h]
  exact ⟨and_congr_right fun _ => x,y,and_congr_right fun _ => m⟩

theorem idle (n0 : 2*highN j.s ≤ r) (nN : r < N) (no : ¬∃ u, s.step i u (r+1)) :
    (s.live (r+1) i ↔ s.live r i) ∧ s.price (r+1) i = s.price r i ∧
      (s.marked (r+1) i ↔ s.marked r i) := by
  by_cases h : 0 ≤ i ∧ i < 109
  swap
  · simp [live,price,marked,h]
  by_cases e : j.A.h (pt j z (s.ix i)) (date a (warmup j+(r+1))) = j.A.h (pt j z (s.ix i)) (date a (warmup j+r))
  · exact s.unchanged h e
  have off : ¬claim j z (s.ix i) (date a (warmup j+r)) ∧ ¬claim j z (s.ix i) (date a (warmup j+(r+1))) := by
    rw [←not_or]
    intro on
    have loc := on.elim claim_range claim_range
    obtain ⟨v,act⟩ := s.win.act_of (s.zone h) n0 nN loc.1 loc.2 e on
    exact no ⟨v,h,act⟩
  simp [live,price,marked,mrk,lev,off.1,off.2]

end StripOn
end
end Gacs.Paper.Contested
