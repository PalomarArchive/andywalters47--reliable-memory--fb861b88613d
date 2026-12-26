module

public import Mine.TracesFill
public import Mine.TracesUse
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

/-! Three slots in a row without a loss are enough. Their first 57,200 dwells hold 22 windows of 2600
dwells, one of which sees no arrival. The row is full from then on, so nothing can arrive later. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

/-- 366 disjoint blocks of 3 slots, all after slot 0, are not all hit by 365 slots. -/
theorem quiet_three (B : Finset ℕ) (few : B.card ≤ 365) :
    ∃ m, 1 ≤ m ∧ m+2 < 1100 ∧ ∀ i ≤ 2, m+i ∉ B := by
  by_contra! all
  have pick : ∀ c ∈ Finset.range 366, c ∈ B.image (fun n => (n-1)/3) := by
    intro c hc
    have lt := Finset.mem_range.mp hc
    obtain ⟨i,hi,mem⟩ := all (3*c+1) (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨_,mem,by omega⟩
  have size := Finset.card_le_card (show Finset.range 366 ⊆ B.image (fun n => (n-1)/3) from pick)
  rw [Finset.card_range] at size
  exact absurd (size.trans Finset.card_image_le) (by omega)

namespace Stage.RecoveryWindow
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {i m n k : ℕ} {a b t u v : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- The 22 short windows at the start of slot m+1. -/
def beat (j : Stage p d) (v : Time) (m n : ℕ) : Time :=
  slot j v (m+1)+(n:Time)*(2600*j.s.high)

theorem beat_mono (j : Stage p d) (v : Time) (m : ℕ) : Monotone (beat j v m) := fun _ _ h => by
  unfold beat
  gcongr

theorem beat_next (j : Stage p d) (v : Time) (m n : ℕ) :
    beat j v m n+2600*j.s.high = beat j v m (n+1) := by
  unfold beat
  push_cast
  ring

theorem beat_purged (j : Stage p d) (v : Time) (m n : ℕ) :
    purged j.A (slot j v m+48775*j.s.high+(n:Time)*(2600*j.s.high)) = beat j v m n := by
  change slot j v m+48775*j.s.high+(n:Time)*(2600*j.s.high)+5700*j.s.high = _
  unfold beat
  rw [slot_step]
  ring

theorem beat_last (j : Stage p d) (v : Time) (m : ℕ) :
    beat j v m 22 ≤ slot j v (m+2)+3700*j.s.high := by
  unfold beat
  rw [slot_step j v (m+1),add_assoc (slot j v (m+1)),←mul_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- Loss-free from slot m+1 to 3700 dwells into slot m+4 and beyond: the row is full by 3700 dwells into
slot m+2, and that slot's window is still. -/
theorem still_of_three (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (room : m+3 < 1100)
    (out : e.planted r a (slot j v (m+3)+3700*j.s.high))
    (clean : ∀ i ≤ 2, ¬e.hit r v (m+1+i)) : e.Still r a v (m+2) := by
  have l : 0 < r.L := by have := lane.l; omega
  have h : r.R < j.s.Q := by have := lane.h; omega
  have quiet (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) :
      ¬fell j e.y k (slot j v (m+1)) (slot j v (m+1+3)) :=
    unhit (N:=3) (fun i hi => clean i (by omega)) lk kr
  have wide (n : ℕ) : slot j v n+3700*j.s.high ≤ slot j v (n+1) := by
    rw [slot_step]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have first : beat j v m 0 = slot j v (m+1) := by simp [beat]
  have low (n : ℕ) : slot j v (m+1) ≤ beat j v m n := first ▸ beat_mono j v m (Nat.zero_le n)
  have top : slot j v (m+3)+3700*j.s.high ≤ slot j v (m+1+3) := wide (m+3)
  have mid : slot j v (m+2)+3700*j.s.high ≤ slot j v (m+3)+3700*j.s.high :=
    add_le_add_left (slot_mono j v (by omega)) _
  have fin (n : ℕ) (hn : n ≤ 22) : beat j v m n ≤ slot j v (m+3)+3700*j.s.high :=
    (beat_mono j v m hn).trans ((beat_last j v m).trans mid)
  have budget : slot j v (m+3)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show m+3 ≤ 1099 by omega)) _).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1099:ℕ):Time)*(54475*j.s.high)+3700*j.s.high =
      v+59917215*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨c,hc,same⟩ := still_among (e:=e) (r:=r) l h (s:=beat j v m) (beat_mono j v m)
    (fun k lk kr bad => quiet k lk kr (fell_mono (low 0) ((fin 22 le_rfl).trans top) bad))
  have seen : e.planted r a (beat j v m (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  have base : v+45490*j.s.high ≤ slot j v m+48775*j.s.high+(c:Time)*(2600*j.s.high) :=
    le_self_add.trans (le_self_add.trans le_self_add)
  have ord : beat j v m c ≤ beat j v m (c+1) := beat_mono j v m (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (beat j v m c) (beat j v m (c+1)) := by
    have := q.fixedSpan (u:=slot j v m+48775*j.s.high+(c:Time)*(2600*j.s.high))
      (t:=beat j v m (c+1)) f init big lane base (by rw [beat_purged]; exact ord)
      ((fin (c+1) (by omega)).trans budget) seen
      (fun k lk kr bad => quiet k lk kr (fell_mono (by rw [beat_purged]; exact low c)
        ((fin (c+1) (by omega)).trans top) bad)) (by rw [beat_purged]; exact same)
    rwa [beat_purged] at this
  have date : v+5654*j.s.high ≤ beat j v m c := by
    refine le_trans ?_ (low c)
    refine le_trans ?_ (show v+45490*j.s.high ≤ slot j v (m+1) from le_self_add)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have full := q.no_hole f lane fixed date (beat_next j v m c).le
    ((fin (c+1) (by omega)).trans budget) seen
  have start : beat j v m c ≤ slot j v (m+2)+3700*j.s.high :=
    (beat_mono j v m (by omega : c ≤ 22)).trans (beat_last j v m)
  refine ⟨out,fun k lk kr bad => quiet k lk kr
    (fell_mono ((low c).trans start) top bad),?_⟩
  rintro ⟨k,lk,kr,missing,_⟩
  exact missing (stays_member (quiet k lk kr) (low c) start
    (mid.trans top) (full k (by omega)))
end Stage.RecoveryWindow

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- Input 1 by losses only: three slots in a row in which the band loses no member. -/
def ThreeL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        ∃ m, m+3 < 1100 ∧ e.planted r' a (slot j v (m+3)+3700*j.s.high) ∧
          ∀ i ≤ 2, ¬e.hit r' v (m+1+i)

theorem still_of_threeL (h : ThreeL) : StillL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,m,room,out,clean⟩ := h g j init e req rem tip w dark
  exact ⟨r',shape,l,hr,m+2,by omega,by omega,still_of_three rem.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape room out clean⟩

theorem actual_of_three (one : ThreeL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := actual_of_still (still_of_threeL one) two three four

/-- Up to 365 hit slots out of 1,100 are harmless, if the exterior stands. -/
def FewHitsL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        e.planted r' a (slot j v 1099+3700*j.s.high) ∧
          ((Finset.range 1100).filter (e.hit r' v)).card ≤ 365

theorem three_of_few (h : FewHitsL) : ThreeL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,out,few⟩ := h g j init e req rem tip w dark
  obtain ⟨m,one,room,free⟩ := quiet_three _ few
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' one
  refine ⟨r',shape,l,hr,m,by omega,fun k o z y => out k o z ⟨y.1,y.2.trans
    (add_le_add_left (slot_mono j v (by omega)) _)⟩,fun i hi bad => free i hi ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),bad⟩
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_three
#print axioms Gacs.Paper.Frontier.GTargets.three_of_few
