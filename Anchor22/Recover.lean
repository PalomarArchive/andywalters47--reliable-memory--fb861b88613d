module

public import Anchor22.Fill
public import Anchor22.ReadRow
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

/-! A swept true-end opening, sustained through the fifth slot.
The broad stroke begins only after every pitch has its own address. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k : ℕ} {a b v s t T F : Time}

namespace Spread

/-- From the full set of actual addresses a radius-zero scan pays all
links after 3,200,341 dwells. -/
theorem row_after_full (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (bill : ¬late e v) (date : F ∈ Set.Icc (start j v) (last j v))
    (full : ∀ k < j.s.Q, here j e.y k F) :
    ∀ t ∈ Set.Icc (finish j F 0) (last j v), addressed j.A e.y t := by
  have scan := interval q f init big (u:=v+45490*j.s.high) le_rfl (deadline j v) (afterLoss bill)
  have seed : cover j e.y F 0 := fun k on => ⟨k,on,full k on,by omega,by omega⟩
  exact fun _ h => (scan.tail (t:=F) date.1).row f seed h.1 h.2

/-- The address at T certifies each original exterior member before
it is used to extend the run to the later reading dates. -/
theorem retain_flanks (q : e.Urgent i v a b) (f : funded j.s)
    (bill : ¬late e v) (clear : e.nearClear r) (day : T ∈ Set.Icc (start j v) (last j v))
    (seen : e.heldFlanks r a T) : e.heldFlanks r a (last j v) := by
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have first : a ≤ T := av.trans (le_self_add.trans (le_self_add.trans day.1))
  have bound := day.2.trans ((deadline j v).trans q.room.le)
  intro k flank t ht
  rcases le_total t T with old|later
  · exact seen k flank t ⟨ht.1,old⟩
  have seed : here j e.y k T :=
    ⟨seen k flank T ⟨first,le_rfl⟩,q.still_at f flank.1 (q.flank_run clear flank ⟨first,bound⟩ seen)⟩
  exact afterLoss bill k flank.1 T day seed t ⟨later,ht.2⟩

theorem no_fall (q : e.Urgent i v a b) (f : funded j.s) (bill : ¬late e v)
    (first : start j v ≤ s) (stop : T ≤ last j v) (clean : j.Swept e.y r s T) :
    ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s T := by
  have warm : v+20*j.s.high ≤ s := by
    rw [beginAt] at first
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first
  rintro k lk kr ⟨w,hw,sw,gone,y,fy,yw,run⟩
  have old := run y ⟨le_rfl,yw⟩
  have seat := q.swept_aligned f clean lk kr warm (stop.trans (deadline j v)) ⟨fy,yw.le.trans hw.2⟩ old
  exact bill ⟨k,kr.trans_le r.inside,y,⟨first.trans fy,yw.le.trans (hw.2.trans stop)⟩,
    ⟨old,seat⟩,w,⟨yw,hw.2.trans stop⟩,sw,gone,run⟩

/-- Every surviving member in the opening has the right address by the
sweep. The old flanks have their uninterrupted runs. -/
theorem filled (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
    (bill : ¬late e v) (first : start j v ≤ s) (stop : T ≤ last j v)
    (seen : e.heldFlanks r a T) (clean : j.Swept e.y r s T)
    (ready : pace j s (42+1) ≤ T) :
    ∀ k < j.s.Q, here j e.y k (pace j s (42+1)) := by
  have few : (e.bare r s).card ≤ 42 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    have width := r.ends
    unfold delta at width
    omega
  have price := stop.trans (deadline j v)
  have base : v+51190*j.s.high ≤ s := (beginAt j v) ▸ first
  have full := q.full_by_flanks f init big shape price seen base few ready
    (no_fall q f bill first stop clean) clean (j.no_rim _ _ _)
  intro k on
  have mem := full _ ⟨le_rfl,ready⟩ k on
  refine ⟨mem,?_⟩
  by_cases out : k < r.L ∨ r.R ≤ k
  · have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
    exact q.still_at f on (q.flank_run shape.clear ⟨on,out⟩
      ⟨av.trans ((le_self_add.trans base).trans le_self_add),ready.trans (price.trans q.room.le)⟩
      (fun n pos z date => seen n pos z ⟨date.1,date.2.trans ready⟩))
  exact q.swept_aligned f clean (by omega) (by omega)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans base)
    price ⟨le_self_add,ready⟩ mem

end Spread

set_option maxHeartbeats 1600000 in
/-- With the larger opening use the actual dates 99,965, 211,765 and
321,565, then the addressed row from 3,412,106 to 3,472,106. -/
theorem Urgent.held_lit (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (bill : ¬Spread.late e v)
    (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q)
    (deep : 22 ≤ r.length) (snug : e.Snug r) (left : e.Apart true) (right : e.Apart false) :
    e.lit v := by
  let s := slot j v 1
  let T := slot j v 5+3700*j.s.high
  let F := pace j s (42+1)
  let D := Spread.finish j F 0
  have day : s = v+99965*j.s.high := by unfold s slot; push_cast; ring
  have end₀ : T = v+321565*j.s.high := by unfold T slot; push_cast; ring
  have fullDate : F = v+211765*j.s.high := by unfold F pace; rw [day]; push_cast; ring
  have readDate : D+60000*j.s.high = v+3472106*j.s.high := by
    unfold D Spread.finish Slow.date
    rw [fullDate]
    push_cast
    ring
  have last₀ : Spread.last j v = v+57656633*j.s.high := by
    unfold Spread.last Spread.finish Slow.date
    rw [Spread.beginAt]
    push_cast
    ring
  have cost {x y : Time} (h : x ≤ y) : v+x*j.s.high ≤ v+y*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right h zero_le) _
  have first : Spread.start j v ≤ s := by rw [Spread.beginAt,day];exact cost (by norm_num)
  have base : v+22*j.s.high+6596*j.s.high ≤ s := by
    rw [add_assoc,←add_mul,day];exact cost (by norm_num)
  have warm : v+5654*j.s.high ≤ s := by rw [day];exact cost (by norm_num)
  have ready : F ≤ T := by rw [fullDate,end₀];exact cost (by norm_num)
  have cover : T ≤ v+1529000*j.s.high := by rw [end₀];exact cost (by norm_num)
  have stop : T ≤ Spread.last j v := by rw [end₀,last₀];exact cost (by norm_num)
  have done : D+60000*j.s.high ≤ Spread.last j v := by rw [readDate,last₀];exact cost (by norm_num)
  have cap := stop.trans (Spread.deadline j v)
  have hot : Spread.start j v ≤ F := first.trans le_self_add
  have width := r.ends
  have size := q.core.size
  unfold delta at width
  have room : rearRoom (j:=j) r := by unfold rearRoom; omega
  have seen := q.held_exterior f init big clear room cover
  have over := q.h_over_from_past f init big clear deep snug left right base cap seen
    (q.center_past f big Contested.clip_clear)
  have sole := q.h_sole_of_over f init big clear edge deep snug base cap seen over
  have clean := q.h_sole_swept f clear warm cap seen sole
  have full := Spread.filled q f init big (brim_of_end clear edge) bill first stop seen clean ready
  have address := Spread.row_after_full q f init big bill ⟨hot,ready.trans stop⟩ full
  have past : Spread.start j v ≤ D := hot.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have keep := Spread.retain_flanks q f bill clear ⟨hot.trans ready,stop⟩ seen
  refine q.read_both f init big clear edge (by unfold Rims.length at deep;omega)
    past (done.trans (Spread.deadline j v)) ?_ ?_
  · exact fun k g z d => keep k g z ⟨d.1,d.2.trans done⟩
  exact fun t ht => address t ⟨ht.1,ht.2.trans done⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
