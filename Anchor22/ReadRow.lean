module

public import Anchor22.DeepAnchor
public import Anchor22.SpeedTurn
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Chain NearTurn
open scoped Classical ENNReal
noncomputable section

namespace RecoveryWindow

variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {i : ℕ} {r : Rims j.s} {v a b D : Time}

set_option maxHeartbeats 1800000 in
theorem Urgent.read_both (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (tip : r.L = 0 ∨ r.R = j.s.Q) (len : r.L < r.R)
    (past : Spread.start j v ≤ D)
    (cap : D+60000*j.s.high ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a (D+60000*j.s.high))
    (row : ∀ t ∈ Set.Icc D (D+60000*j.s.high), addressed j.A e.y t) : e.lit v := by
  have size := q.core.size
  have edges := r.ends
  have inside := r.inside
  unfold delta at edges
  have ripe : v+200*j.s.high ≤ D := by
    rw [Spread.beginAt] at past
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans past
  have hot : v+22*j.s.high ≤ D := by
    rw [Spread.beginAt] at past
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans past
  have early : v+20*j.s.high ≤ D :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hot
  have bt : b ≤ D := q.land.drySide.le.trans (le_self_add.trans early)
  have ad := (le_self_add.trans q.land.near.le).trans bt
  have check := (span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add cap).checks
  have shelf (c : Bool) : Ledge105 j e.y c 105 D (D+60000*j.s.high) := by
    refine ⟨by omega,le_rfl,?_,?_,?_,?_,?_⟩
    · intro n hn
      have pos : NearTurn.seat j c n < j.s.Q := seat_lt (by omega)
      exact ⟨j.ground,le_self_add,fun t ht => ((row t ht).2 _ pos).1,
        fun t ht => check _ pos t ⟨past.trans ht.1,ht.2⟩⟩
    · exact fun t ht n hn => ((row t ht).2 _ (seat_lt (by omega))).2
    · intro t ht n hn
      have bond (k : ℕ) (on : k+1 < j.s.Q) : joint j.A e.y t k := (row t ht).1.1.2 k on
      cases c
      · have h := bond (j.s.Q-1-(n+1)) (by omega)
        unfold joint at h
        rw [show j.s.Q-1-(n+1)+1 = j.s.Q-1-n by omega] at h
        exact Thirteen.swap _ _ true h
      exact bond n (by omega)
    · intro t ht
      have pos : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
      have both := (row t ht).2 _ pos
      exact q.quiet_end f c ⟨hot.trans ht.1,ht.2.trans cap⟩ both.1 both.2
    intro t ht
    refine ⟨q.deep_age (k:=NearTurn.seat j c 105) f init big cover len ?_ ?_
      ⟨ad.trans ht.1,ht.2.trans (cap.trans q.room.le)⟩ (ht.2.trans cap)
      (fun n side z d => seen n side z ⟨d.1,d.2.trans ht.2⟩),
      q.deep_low (k:=NearTurn.seat j c 105) cover ?_
      ⟨ad.trans ht.1,ht.2.trans (cap.trans q.room.le)⟩ (ht.2.trans cap)
      (fun n side z d => seen n side z ⟨d.1,d.2.trans ht.2⟩)⟩
    · intro n hn lo
      unfold flank
      cases c <;> simp only [NearTurn.seat,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
    · cases c <;> simp [NearTurn.seat]; omega
    unfold flank
    rcases tip with t|t <;> cases c <;> simp only [NearTurn.seat,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have done : D+59000*j.s.high+2*j.s.high ≤ D+60000*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine ⟨D+59000*j.s.high,ripe.trans le_self_add,done.trans cap,?_,
    .inl (q.framed (T:=D+60000*j.s.high) r (fun k on o => cover k on o)
      (fun k on o w h => seen k ⟨on,o⟩ w h) (le_self_add.trans done))⟩
  intro t ht
  have day : t ∈ Set.Icc D (D+60000*j.s.high) := ⟨le_self_add.trans ht.1,ht.2.le.trans done⟩
  apply q.land.one_period f q.core q.room ⟨bt.trans day.1,day.2.trans cap⟩ (row t day)
  intro k on out _
  have low : D+2814*j.s.high+(105:Time)*(534*j.s.high) ≤ t := by
    rw [show D+2814*j.s.high+(105:Time)*(534*j.s.high) = D+58884*j.s.high by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ht.1
  obtain ⟨c,eq⟩ : ∃ c, NearTurn.seat j c 0 = k := by
    rcases out with h|h
    · exact ⟨true,h.symm⟩
    exact ⟨false,by simp [NearTurn.seat]; omega⟩
  have clock := (shelf c).turned (k:=0) low day.2 (by decide)
  unfold NearTurn.lip at clock
  rw [eq] at clock
  change (Seventeen.row j.A e.y t k).age.on + j.s.Q/2 + 1 < j.s.U
  omega

end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
