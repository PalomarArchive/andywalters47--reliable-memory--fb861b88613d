module

public import Anchor22.Fill
public import Anchor22.ReadRow
public import Bind22.FlankRole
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

/-! The reading step after `early_found`. Five slots in a row without a loss fill the row by 111800 dwells after the first;
from then on a joined pair stays joined. So either all pairs are joined at one date and the row is read, or one pair in the
opening is open all the time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b s t u v D T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
  (size : r.R ≤ r.L+42) (base : v+51190*j.s.high ≤ s) (long : s+221600*j.s.high ≤ T) (cap : T ≤ v+60000000*j.s.high)
  (seen : e.heldFlanks r a T) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s T) (clean : j.Swept e.y r s T)
  (rim : ¬j.RimLate e.y s T)
include q f init big shape size base long cap seen none clean rim

/-- The row is full of tested members from 111800 dwells after s. -/
theorem Urgent.wide_occupied : e.occupied (s+111800*j.s.high) T := by
  have few : (e.bare r s).card ≤ 42 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  have at' : pace j s (42+1) = s+111800*j.s.high := by unfold pace; push_cast; ring
  have ready : pace j s (42+1) ≤ T := by
    rw [at']
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have full := q.full_by_flanks f init big shape cap seen base few ready none clean rim
  rw [at'] at full ready
  have check := (span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add cap).checks
  have past : Spread.start j v ≤ s := by rw [Spread.beginAt]; exact base
  exact fun k on => ⟨j.ground,ready,fun t ht => full t ht k on,
    fun t ht => check _ on t ⟨(past.trans le_self_add).trans ht.1,ht.2⟩⟩

/-- In the full row every pitch has its own address. -/
theorem Urgent.wide_placed (ht : t ∈ Set.Icc (s+111800*j.s.high) T) (on : k < j.s.Q) :
    (Seventeen.row j.A e.y t k).kind = .member ∧ (Seventeen.row j.A e.y t k).addr.val = (k:ℤ) := by
  have mem := (q.wide_occupied f init big shape size base long cap seen none clean rim k on).live t ht
  have st : s ≤ t := le_self_add.trans ht.1
  refine ⟨mem,?_⟩
  by_cases out : k < r.L ∨ r.R ≤ k
  · have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
    exact q.still_at f on (q.flank_run shape.clear ⟨on,out⟩
      ⟨av.trans ((le_self_add.trans base).trans st),ht.2.trans (cap.trans q.room.le)⟩
      (fun n pos z date => seen n pos z ⟨date.1,date.2.trans ht.2⟩))
  exact q.swept_aligned f clean (by omega) (by omega)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans base) cap ⟨st,ht.2⟩ mem

/-- If all pairs are joined at one date, the row is read. -/
theorem Urgent.wide_read (len : r.L < r.R) (tip : r.L = 0 ∨ r.R = j.s.Q) (lo : s+112000*j.s.high ≤ D)
    (hi : D+60000*j.s.high ≤ T) (all : ∀ k, k+1 < j.s.Q → joint j.A e.y D k) : e.lit v := by
  have full := q.wide_occupied f init big shape size base long cap seen none clean rim
  have warm : s+111800*j.s.high+41*j.s.high ≤ D := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  have past : Spread.start j v ≤ D := by
    rw [Spread.beginAt]
    exact base.trans (le_self_add.trans lo)
  refine q.read_both f init big shape.clear tip len past (hi.trans cap)
    (fun n o w h => seen n o w ⟨h.1,h.2.trans hi⟩) (fun t ht => ?_)
  have here' : t ∈ Set.Icc (s+111800*j.s.high) T := ⟨(le_self_add.trans warm).trans ht.1,ht.2.trans hi⟩
  have placed (k) (on : k < j.s.Q) := q.wide_placed f init big shape size base long cap seen none clean rim here' on
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro k on
    simp [(placed _ on).1,Kind.live]
  · intro k on
    exact full.lock f on warm ht.1 here'.2 (all k on)
  intro k on
  rw [Twelve.index,(placed k on).2,Int.emod_eq_of_lt (by omega) (by omega)]

/-- If the row is not read, one pair of the opening is open all the time from 112000 to 161600 dwells after s. -/
theorem Urgent.wide_seam (len : r.L < r.R) (tip : r.L = 0 ∨ r.R = j.s.Q) (dark : ¬e.lit v) :
    ∃ k, k+1 < j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
      ∀ t ∈ Set.Icc (s+112000*j.s.high) (s+161600*j.s.high), ¬joint j.A e.y t k := by
  have full := q.wide_occupied f init big shape size base long cap seen none clean rim
  have hi : s+161600*j.s.high+60000*j.s.high ≤ T := by rwa [add_assoc,←add_mul,show (161600+60000:Time) = 221600 by norm_num]
  have lo : s+112000*j.s.high ≤ s+161600*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have DT : s+161600*j.s.high ≤ T := le_self_add.trans hi
  have miss : ¬∀ k, k+1 < j.s.Q → joint j.A e.y (s+161600*j.s.high) k := fun all =>
    dark (q.wide_read f init big shape size base long cap seen none clean rim len tip lo hi all)
  push Not at miss
  obtain ⟨k,on,cut⟩ := miss
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have inn : ¬(k+1 < r.L ∨ r.R ≤ k) := fun o => cut (q.held_joint f shape.clear on o
    ⟨av.trans ((le_self_add.trans base).trans le_self_add),DT.trans (cap.trans q.room.le)⟩
    (fun n o w h => seen n o w ⟨h.1,h.2.trans DT⟩))
  refine ⟨k,on,by omega,by omega,fun t ht yes => cut ?_⟩
  refine full.lock f on ?_ ht.2 DT yes
  rw [add_assoc,←add_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ht.1
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
