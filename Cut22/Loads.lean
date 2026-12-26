module

public import Cut22.Sides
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

/-! A mark is cleared only at a clean read. A load is released only after several clean reads in a row, so both partners were
linked for more than an upper dwell before. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- The release counter. -/
def meter (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) : ℕ := (j.clearClock.wait (j.A.h (pt j z k) (date a n))).val

def cleanRead (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) : Prop :=
  ¬anyExposed (ear j z a n k) ∧ ¬Fourteen.higher (ear j z a n k)

theorem live_claim (c : claim j z k (date a n)) : (j.fields.repair (j.A.h (pt j z k) (date a n))).kind.live :=
  live_of (f := j.fields) c.1

namespace Call
variable (c : Call j z a k u w) (m₀ : claim j z k (date a u)) (m₁ : claim j z k (date a w))
include c m₀ m₁

theorem step : Gap15.clearStep (ear j z a u k) (j.fields.delay (j.A.h (pt j z k) (date a u)))
      (j.clearClock.wait (j.A.h (pt j z k) (date a u))) =
    ((j.fields.repair (j.A.h (pt j z k) (date a w))).healing,(j.fields.repair (j.A.h (pt j z k) (date a w))).decaying,
      j.fields.delay (j.A.h (pt j z k) (date a w)),j.clearClock.wait (j.A.h (pt j z k) (date a w))) := by
  obtain ⟨i,_,same,e⟩ := j.clearClock.update _ _ c.made (live_claim m₀) (live_claim m₁)
  rw [same ⟨_,_,rfl⟩] at e
  exact e

/-- A mark is cleared at a clean read. -/
theorem clears (old : stamp j z a u k) (new : ¬stamp j z a w k) : cleanRead j z a u k := by
  rw [cleanRead,←not_or]
  intro h
  have e := congrArg (fun x => x.2.1) (c.step m₀ m₁)
  change (Gap15.repairControl _ _).2.1 = markAt j.fields (pt j z k) (date a w) at e
  rw [Gap15.keep_mark _ _ h old] at e
  exact new e.symm

/-- A changed load is zero and unmarked, its read was clean and its counter had run out. -/
theorem release (new : load j z a w k ≠ load j z a u k) :
    load j z a w k = 0 ∧ ¬stamp j z a w k ∧ cleanRead j z a u k ∧ meter j z a u k = 1 := by
  have e := c.step m₀ m₁
  have e₁ := congrArg (fun x => x.1.val) e
  have e₂ := congrArg (fun x => x.2.1) e
  change (if (waitStep (decide (¬anyExposed (ear j z a u k) ∧ ¬Fourteen.higher (ear j z a u k))) (j.clearClock.wait (j.A.h (pt j z k) (date a u)))).1
    then (0:Reach) else (j.fields.repair (j.A.h (pt j z k) (date a u))).healing).val = load j z a w k at e₁
  change (Gap15.repairControl _ _).2.1 = markAt j.fields (pt j z k) (date a w) at e₂
  split at e₁
  · rename_i fire
    have q : cleanRead j z a u k ∧ meter j z a u k = 1 := by
      unfold waitStep at fire
      unfold meter cleanRead
      split_ifs at fire; simp_all
    rw [Gap15.clear_mark _ _ q.1.1 q.1.2] at e₂
    exact ⟨e₁.symm,fun h => Bool.false_ne_true (e₂.trans h),q⟩
  · exact (new e₁.symm).elim

/-- A counter below its top value was lowered by a clean read. -/
theorem meter_back (low : meter j z a w k < Control.releaseDelay) :
    cleanRead j z a u k ∧ meter j z a u k ≤ meter j z a w k+1 := by
  have e := congrArg (fun x => x.2.2.2.val) (c.step m₀ m₁)
  change (waitStep (decide (¬anyExposed (ear j z a u k) ∧ ¬Fourteen.higher (ear j z a u k))) (j.clearClock.wait (j.A.h (pt j z k) (date a u)))).2.val =
    meter j z a w k at e
  have b := (j.clearClock.wait (j.A.h (pt j z k) (date a u))).isLt
  rw [←e] at low ⊢
  unfold waitStep at low ⊢
  unfold meter cleanRead
  split_ifs at low ⊢ <;> simp_all [loaded]; omega

end Call

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

/-- One step back from a running counter. -/
theorem back (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : claim j z k (date a n))
    (low : meter j z a n k < Control.releaseDelay) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧ claim j z k (date a u) ∧ cleanRead j z a u k ∧
      meter j z a u k ≤ meter j z a n k+1 := by
  obtain ⟨u,w,c,wn,nw,stay⟩ := W.last_call (by omega) (by omega) (by omega) late nN on.1
  have same := stay n wn le_rfl
  have now : claim j z k (date a w) := by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [←same]
  have eq : meter j z a w k = meter j z a n k := by unfold meter; rw [same]
  have uw := c.lt
  have old : claim j z k (date a u) := by
    by_contra no
    have no' : ¬member j.A (pt j z k) (date a u) := by
      intro h
      have held := c.spread.2.2.1
      have run := W.run (by omega) (k := k) (m := u) (n := w) (by omega) (by omega) uw.le (by omega) (fun i l e => by
        rcases Nat.lt_or_ge i w with q|q
        · unfold member; rw [held i l q]; exact h
        · rw [show i = w by omega]; exact now.1)
      exact no ⟨h,by rw [←j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact now.2⟩
    obtain ⟨t,r,row⟩ := c.read
    have col : j.A.h (pt j z k) t = j.A.h (pt j z k) (date a u) := congrFun row (pt j z k)
    have latent := W.graft k (by rw [abs_le]; omega) k0 kQ t _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega)) r
      (by unfold member at no' ⊢; rwa [col]) now
    rw [col] at latent
    have full := j.clearClock.birth _ _ c.made latent now.1
    have : meter j z a w k = Control.releaseDelay := by
      unfold meter; rw [full]; rfl
    omega
  obtain ⟨x,y⟩ := c.meter_back old now (by omega)
  exact ⟨u,w,c,wn,nw,old,x,by omega⟩

/-- Both partners were linked for more than an upper dwell before a release. -/
theorem long_link (zone : anchor-306 ≤ k ∧ k ≤ anchor+306) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 48*highN j.s ≤ u) (uN : u ≤ N) (on : claim j z k (date a u))
    (now : cleanRead j z a u k) (one : meter j z a u k = 1) (i : Contested.inner j k dir) :
    ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a n (edge k dir) := by
  have big : 3 < Control.releaseDelay := by decide
  obtain ⟨u1,w1,c1,a1,b1,on1,clean1,m1⟩ := W.back (by omega) k0 kQ (by omega) uN on (by omega)
  have s1 := c1.spread
  obtain ⟨u2,w2,c2,a2,b2,on2,clean2,_⟩ := W.back (by omega) k0 kQ (n := u1) (by omega) (by omega) on1 (by omega)
  have s2 := c2.spread
  have H := lag_high j.s
  have slack := lag_slack j.s
  have ap := (W.apart (by omega) (by omega) (by omega) c2 c1 (by have := lag_pos j.s; omega) (by omega) (.inl on1.1)).2
  have t0 := (W.settled (by omega) k0 kQ uN on i now.1 now.2).1
  have t1 := (W.settled (by omega) k0 kQ (by omega) on1 i clean1.1 clean1.2).1
  have t2 := (W.settled (by omega) k0 kQ (by omega) on2 i clean2.1 clean2.2).1
  have e0 : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q := by
    cases dir
    · change 0 < k at i; constructor <;> simp only [edge,Bool.false_eq_true,ite_false] <;> omega
    · change k < j.s.Q-1 at i; constructor <;> simp only [edge,ite_true] <;> omega
  intro n un nu
  have whole (q : ℤ) (qZone : anchor-308 ≤ q ∧ q ≤ anchor+308) (q0 : 0 ≤ q) (qQ : q < j.s.Q) (x0 : claim j z q (date a u)) (x1 : claim j z q (date a u1))
      (x2 : claim j z q (date a u2)) (r : ℕ) (l : u2 ≤ r) (h : r ≤ u) : claim j z q (date a r) := by
    rcases le_total r u1 with g|g
    · exact W.steady (by omega) q0 qQ (by omega) (by omega) x2.1 x1 l g
    · exact W.steady (by omega) q0 qQ (by omega) uN x1.1 x0 g h
  have L := whole (edge k dir) (by unfold edge;split <;> omega) e0.1 (by omega) t0.1 t1.1 t2.1
  have R := whole (edge k dir+1) (by unfold edge;split <;> omega) (by omega) e0.2 t0.2.1 t1.2.1 t2.2.1
  exact ⟨L n (by omega) nu,R n (by omega) nu,W.contact_lasts (by unfold edge;split <;> omega) e0.1 e0.2 (n := u2) (by omega) (by omega) (by omega)
    (fun r x y => L r x (by omega)) (fun r x y => R r x (by omega)) t2.2.2⟩

end Window
end
end Gacs.Paper.Contested
