module

public import Gacs.Paper.Gap15.ClearArea
public import Gacs.Paper.S17.RearLine
public import Gacs.Paper.S19.Candidate

/-! G → F. Discharge the forward and rear service guards of §17.2 using the one already-required clean §19.5 history. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Seventeen 
namespace RecoveryBand
variable {s : Level} {S D : Type} {A : Fifteen.Scene s S D}
    {x y : ℤ} {a : Time} {r : Rims s} {i : ℕ}

def band (A : Fifteen.Scene s S D) (x : ℤ) (r : Rims s) (a : Time) :=
  Gap15.clearArea A (x-2*A.M.B) (x+((s.Q:ℤ)+2)*A.M.B)
    (purged A a) (rounds A (purged A a) r.length)

/-- The actual unhurt interval of the candidate is much longer than
the entire recovery charge, even with the extra lookback of a guard. -/
private theorem span (h : Time) :
    100005*h ≤ Fifteen.splitT Fifteen.paidIsland h := by
  have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  have b : p₂ = 2838 := rfl
  rw [Fifteen.splitT,tau,p,b,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- In either direction a turn reads only real in-colony sites and a
two-body fringe. Even their full guard rectangles lie inside the
single §19.5 damage test used by the handover. -/
theorem from_clean (size : A.M.B = s.B)
    (g : ∀ y, Nineteen.tested s x y → ∀ w ≤ sewnAt A a r,
      sewnAt A a r < w+Fifteen.splitT Fifteen.paidIsland A.M.P.upper+A.M.P.upper →
      A.h y w ∉ A.M.L.bad) : band A x r a := by
  intro y w low high late stop
  apply g
  · rw [size] at low high
    have width : 210*(s.B:ℤ) ≤ (s.Q:ℤ)*s.B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (stages s).1) (by positivity)
    unfold Nineteen.tested
    ring_nf at low high ⊢
    constructor <;> linarith only [low,high,width,show (0:ℤ) ≤ s.B by positivity]
  · unfold sewnAt
    exact stop.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 2772) zero_le) _).trans le_self_add)
  have c : a < w+5*A.M.P.upper := le_self_add.trans_lt late
  exact ((healing_budget A a r).trans_lt (add_lt_add_left c _)).trans_le (by
    rw [add_assoc,←add_mul,show (5:Time)+100000=100005 by norm_num]
    exact (add_le_add_right (span _) _).trans le_self_add)

/-- The localized test inside a single funded turn. The same result
works on the rear support line and on the receiver's wider strip. -/
theorem read (g : band A x r a) (idx : i < s.Q)
    (loc : |y-Seventeen.baseAt A x i| ≤ 2*(A.M.B:ℤ)) {u : Time}
    (early : purged A a ≤ u) (late : u ≤ rounds A (purged A a) r.length) :
    Fourteen.guard A.M A.h y u true := by
  apply Gap15.clearArea.guard g _ (early.trans_lt (lt_add_of_pos_right _ (A.M.P.pos.trans_le A.M.P.ordered))) late
  have h := abs_le.mp loc
  have l : (0:ℤ) ≤ (i:ℤ)*A.M.B := by positivity
  have m : (i:ℤ)*A.M.B ≤ (s.Q:ℤ)*A.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast idx.le) (by positivity)
  unfold Seventeen.baseAt at h
  rw [add_mul]
  exact ⟨by omega,by omega⟩

/-- Cover all the witnesses of Zone.guards without extra clean history. -/
theorem forward (g : band A x r a) (k : i < r.length)
    (m : |y-r.point A x (i+1)| ≤ 2*(A.M.B:ℤ)) {u : Time}
    (early : armed A (preparedAt A (purged A a) i) < u+3*A.M.P.upper)
    (late : u ≤ testedUntil A (purged A a) i) :
    Fourteen.guard A.M A.h y u true := by
  have b : purged A a ≤ preparedAt A (purged A a) i := le_self_add.trans le_self_add
  have lo : purged A a ≤ u := by
    apply le_of_add_le_add_right
    exact le_trans (add_le_add b (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 79) zero_le)) early.le
  have hi := earlier A (purged A a) (Nat.succ_le_of_lt k)
  rw [advance_clock] at hi
  exact read g ((r.motion k).2.1.trans_le r.inside) m lo (late.trans (le_self_add.trans hi))

/-- Every observation of the Δ rear support sites is already paid
for by the same clean candidate, up to and including the reserve. -/
theorem rear (g : band A x r a) (k : i < r.length) {n : ℕ} (l : n < delta)
    {u : Time} (early : rounds A (purged A a) i ≤ u)
    (late : u ≤ rounds A (purged A a) (i+1)) :
    Fourteen.guard A.M A.h (Seventeen.baseAt A x (r.behind i n)) u true := by
  exact read g (r.enough k l.le) (by simp) (le_self_add.trans early)
    (late.trans (earlier A (purged A a) (Nat.succ_le_of_lt k)))

end RecoveryBand

end
end Gacs.Paper.Frontier
