module

public import Gacs.Paper.S17.OlderLetters
public import Gacs.Paper.S17.OldClock

/-! G → §16.1. Work one bounded interval earlier than a surviving old observation. The previous-stage contact at a fresh age zero is then impossible. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Converting 533 upper dwells to actual switches retains one
extra upper dwell for the held start. -/
theorem Holding.shorter (h : Holding A x u v) (short : v ≤ u+533*s.high) :
    h.n ≤ 801 := by
  have l := h.elapsed.trans (add_le_add_left short _)
  rw [add_assoc,←add_one_mul] at l
  have y := le_of_add_le_add_left l
  have ratio := (limits s).2.2.2.2
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s).2.2.1
  apply le_of_mul_le_mul_left _ (show 0 < (2:Time) by norm_num)
  have p := mul_le_mul_of_nonneg_left ratio (by positivity : (0:Time) ≤ 534)
  have s₀ := mul_le_mul_of_nonneg_left y (by norm_num : (0:Time) ≤ 2)
  rw [← NNReal.coe_le_coe]
  simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,
    NNReal.coe_natCast,NNReal.coe_one] at p s₀
  push_cast
  linarith

/-- On the full enlarged window, charge at most 801 prior
updates of the same nonmember. -/
theorem Column.earlier (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m ≤ lossJ s)
    (past : a+A.M.P.upper < u) (l : u ≤ t) (q : t ≤ u+533*s.high)
    (seen : viewed A x u) :
    Mature (atCell A ⟨x,u⟩) (m+801) ∧
      index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead := by
  have stays := c.old_unbroken law orders span stock limit
  have idx := c.preserved law stays past l le_rfl
    (show presentResidue A x t (index (atCell A ⟨x,t⟩).toHead) from ⟨stock.live,rfl⟩)
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,t⟩) l
    (fun v k => c.old_live stays (past.trans_le k.1) k.2 law stock.live)
      past le_rfl seen span
  have prev := h.older_role law stock
  exact ⟨⟨prev.live,prev.former,prev.age.trans
    (Nat.add_le_add_left (Nat.add_le_add_left (h.shorter q) m) _)⟩,idx.2⟩

/-- Look far enough back on a still-old nonmember to exclude
a last-age reading. This uses the actual pressure and channel
priorities, including inputs that would finish immediately. -/
theorem Column.precut (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (clock : LastClock A)
    (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m ≤ lossJ s)
    (past : a+A.M.P.upper < u)
    (delay : u+267*s.high ≤ t) (q : t ≤ u+533*s.high)
    (seen : ∀ v ∈ Set.Icc u t, viewed A x v) :
    (atCell A ⟨x,u⟩).age.val ≠ s.U-1 := by
  intro final
  have actual (v : Time) (l : v ∈ Set.Icc u t) :=
    (c.earlier law orders span stock limit (past.trans_le l.1) l.2
      (q.trans (add_le_add_left l.1 _)) (seen v l)).1
  have history : IntervalChecks A.M A.h x u t := by
    refine ⟨c.ground.tests,c.ground.regular.right,c.ground.regular.finite,
      fun v l h => (c.ground.letters _ (actual v ⟨l,h⟩).live).1,fun v l h => ?_⟩
    exact (seen v ⟨l,h⟩ v le_rfl (lt_add_of_pos_right _ (by
      rw [c.high]; exact (limits s).2.2.1.trans_le (limits s).2.2.2.1))).2
  apply clock.cleared history _ (by rw [c.high]; exact delay)
  intro v l
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,v⟩) l.1
    (fun r k => (actual r ⟨k.1,k.2.trans l.2⟩).live)
    past l.2 (seen u ⟨le_rfl,l.1.trans l.2⟩) span
  have y := actual v l
  exact ⟨y.live,y.former,h.terminal law clock final y.former⟩

end
end Gacs.Paper.Seventeen.Locus
