module

public import Mine.QuietWindow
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

/-! If every loss lies within 27,000 upper dwells of some pitch's first loss, before or after, at most
42 slots are hit: each of at most 21 pitches has one first loss, and it reaches at most two slots.
Both directions are needed. A chain of refills that runs out of load falls back to its source, so its
losses come before the source's own. -/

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
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The member at pitch k, present since some date from s on, is lost exactly at w. -/
def lossAt (j : Stage p d) (x : ℤ) (k : ℕ) (s w : Time) : Prop :=
  s < w ∧ switch j.A.h (Seventeen.baseAt j.A x k) w ∧
    ¬member j.A (Seventeen.baseAt j.A x k) w ∧
    ∃ c, s ≤ c ∧ c < w ∧ ∀ u ∈ Set.Ico c w, member j.A (Seventeen.baseAt j.A x k) u

/-- The first loss at this pitch after s. -/
def firstAt (j : Stage p d) (x : ℤ) (k : ℕ) (s w : Time) : Prop :=
  lossAt j x k s w ∧ ∀ w' < w, ¬lossAt j x k s w'

theorem firstAt.unique {s w z : Time} (h : firstAt j x k s w) (g : firstAt j x k s z) : w = z := by
  rcases lt_trichotomy w z with c|c|c
  · exact absurd h.1 (g.2 _ c)
  · exact c
  exact absurd g.1 (h.2 _ c)

/-- Every loss in the band is within 27,000 upper dwells of a first loss in the band. -/
def Traced (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop :=
  ∀ k, r.L ≤ k → k < r.R → ∀ w ≤ slot j v 1100, lossAt j e.y k (slot j v 0) w →
    ∃ k', r.L ≤ k' ∧ k' < r.R ∧ ∃ w', firstAt j e.y k' (slot j v 0) w' ∧
      w' ≤ w+27000*j.s.high ∧ w ≤ w'+27000*j.s.high

theorem few_of_traced {r : Rims j.s} (l : 0 < r.L) (h : r.R < j.s.Q) (tr : e.Traced r v) :
    ((Finset.range 1100).filter (e.hit r v)).card ≤ 42 := by
  have root (n : ℕ) (mem : n ∈ (Finset.range 1100).filter (e.hit r v)) :
      ∃ k', r.L ≤ k' ∧ k' < r.R ∧ ∃ w', firstAt j e.y k' (slot j v 0) w' ∧
        w' ≤ slot j v (n+1)+27000*j.s.high ∧ slot j v n < w'+27000*j.s.high := by
    obtain ⟨on,k,lk,kr,w,date,sw,gone,c,sc,cw,old⟩ := Finset.mem_filter.mp mem
    have lt := Finset.mem_range.mp on
    have base := slot_mono j v (Nat.zero_le n)
    obtain ⟨k',lo,hi,w',one,ww,due⟩ := tr k lk kr w
      (date.2.trans (slot_mono j v (by omega : n+1 ≤ 1100)))
      ⟨base.trans_lt date.1,sw,gone,c,base.trans sc,cw,old⟩
    exact ⟨k',lo,hi,w',one,ww.trans (add_le_add_left date.2 _),date.1.trans_le due⟩
  choose! K lo hi W one early late using root
  let F (n : ℕ) : ℕ × Bool := (K n,decide (n%2=0))
  have order {n q : ℕ} (hn : n ∈ (Finset.range 1100).filter (e.hit r v))
      (hq : q ∈ (Finset.range 1100).filter (e.hit r v)) (eq : F n = F q) : ¬n < q := by
    intro lt
    obtain ⟨sameK,sameB⟩ := Prod.mk.inj eq
    have o := one q hq
    rw [←sameK] at o
    have sameW : W n = W q := (one n hn).unique o
    have far : n+2 ≤ q := by
      have := decide_eq_decide.mp sameB
      omega
    have z := late q hq
    rw [←sameW] at z
    have top : W n+27000*j.s.high ≤ slot j v (n+2) := by
      refine (add_le_add_left (early n hn) _).trans ?_
      rw [slot_step j v (n+1),add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    exact absurd (z.trans_le top) (not_lt.mpr (slot_mono j v far))
  have inj : Set.InjOn F ((Finset.range 1100).filter (e.hit r v) : Finset ℕ) := by
    intro n hn q hq eq
    rcases lt_trichotomy n q with c|c|c
    · exact absurd c (order hn hq eq)
    · exact c
    exact absurd c (order hq hn eq.symm)
  have size := Finset.card_le_card_of_injOn (t:=Finset.Ico r.L r.R ×ˢ Finset.univ) F
    (fun n hn => Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨lo n hn,hi n hn⟩,Finset.mem_univ _⟩)) inj
  have width := r.middle l h
  rw [Finset.card_product,Nat.card_Ico,Finset.card_univ,Fintype.card_bool] at size
  unfold delta at width
  omega

/-- Traced losses, a surviving exterior and no failed bids give a calm slot. -/
theorem calm_of_traced {r : Rims j.s} (l : 0 < r.L) (h : r.R < j.s.Q) (tr : e.Traced r v)
    (outside : ∀ n < 1100, e.planted r a (j.warmEnd (slot j v n) r))
    (bids : ∀ n < 1100, ¬Chain.LostBid j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    ∃ n < 1100, e.Calm r a (slot j v n) :=
  calm_of_few l h ((few_of_traced l h tr).trans (by decide)) outside bids
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.calm_of_traced
