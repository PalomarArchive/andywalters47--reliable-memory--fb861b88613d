module

public import Gacs.Paper.S17.Relight.SlotRequest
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

/-! §17.2. Any of the charged intervals may provide the actual two-dwell crossing. -/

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



/-- The last possible observation ends by 59,967,990 H. The
computation includes the pre-Purge delay on every attempt. -/
theorem slot_dates {r : Rims j.s} (v : Time) (l : 0 < r.L) (h : r.R < j.s.Q)
    {n : ℕ} (index : n < 1100) :
    v+45490*j.s.high ≤ slot j v n ∧ j.warmEnd (slot j v n) r ≤ v+60000000*j.s.high := by
  have s : r.length ≤ 21 := r.middle l h
  have width : (r.length:Time) ≤ 21 := by exact_mod_cast s
  have high : (n:Time) ≤ 1099 := by exact_mod_cast (by omega : n ≤ 1099)
  refine ⟨le_self_add,?_⟩
  rw [warmEnd,serviceTail,ite_eq_left s]
  change v+45490*j.s.high+n*(54475*j.s.high)+5700*j.s.high+
    (r.length:Time)*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+170*j.s.high) ≤ _
  calc
    _ ≤ v+45490*j.s.high+1099*(54475*j.s.high)+5700*j.s.high+
      21*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+170*j.s.high) := by gcongr
    _ = v+59967990*j.s.high := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

namespace Urgent
variable (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Read the row during the last two dwells of any completed service.
The exterior age bound uses the full 60 million dwell budget. -/
theorem observed_by {u : Time} (f : funded j.s) (L : 0 < r.L) (R : r.R < j.s.Q)
    (cover : e.contained r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (row : ∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r), addressed j.A e.y t) :
    e.lit v := by
  have after := observation_starts (j:=j) (r:=r) (le_self_add.trans later)
  refine ⟨j.observeAt u r,after,observe_end.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => (cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) (le_self_add.trans observe_end.le))⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) :=
    ⟨h.1,h.2.le.trans observe_end.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans last⟩
    (row t date) ?_
  intro k on out _
  have ext : flank (j:=j) r k := by
    unfold outer at out
    exact ⟨on,by omega⟩
  have at' := (le_self_add.trans q.land.near.le).trans bt
  have young := q.age_through_budget cover ext ⟨at',date.2.trans (last.trans q.room.le)⟩
    (date.2.trans last) (fun n g z d => seen n g z ⟨d.1,d.2.trans date.2⟩)
  have := q.core.size
  omega

/-- The original seam interface still supplies the row. -/
theorem crossed_by {u : Time} (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (L : 0 < r.L) (R : r.R < j.s.Q)
    (cover : e.contained r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r))
    (joined : j.seams e.y u r) : e.lit v := by
  apply q.observed_by f L R cover later last seen
  exact fun _ d => q.crossed_row f init big L R cover later last seen front joined d
end Urgent

/-- Establish occupancy first. A seam cannot block the membership
conclusion, which precedes the synchronization proof in §17.2. -/
theorem front_of_live {u : Time} {r : Rims j.s} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Lane r) (start : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (stays : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
    (owners : j.inherited e.y r (purged j.A u) (j.warmEnd u r))
    (bids' : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)) :
    Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
  have later : v ≤ u := le_self_add.trans start
  have watch := watch_attempt q.hit q.room later last
  have kept := q.ridge_held f shape.l shape.h shape.cover later last seen stays
  have outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc (purged j.A u) (j.warmEnd u r), j.heldPair e.y t k := by
    intro k on out t date
    have ab := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
    have at' : a ≤ t :=
      ab.trans (later.trans (le_self_add.trans date.1))
    have l : flank (j:=j) r k := ⟨by omega,by omega⟩
    have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
    exact ⟨(seen k l _ ⟨at',date.2⟩).1,(seen _ h _ ⟨at',date.2⟩).1,
      q.ridge_joint f shape.cover on out ⟨at',date.2.trans (last.trans q.room.le)⟩
        (fun i c w d => seen i c w ⟨d.1,d.2.trans date.2⟩)⟩
  have rear : j.backingAt e.y (purged j.A u) r :=
    paid_backing f watch kept (q.paid_age f init big start last)
      (by have := shape.l;omega) (after_rounds.trans le_self_add) outside owners
  have far := far_backing (j:=j) (x:=e.y) (r:=r) (by have := shape.l;omega)
    (r.middle (by have := shape.l;omega) (by have := shape.h;omega))
    (after_rounds.trans le_self_add) outside
  have bids := q.bids_no_loss f shape.l shape.h shape.cover start last seen bids'
  exact q.ridge_front f shape.l shape.h shape.cover later last seen stays
    (fun _ k r m => q.band_wait f init big start last kept rear far k r m) bids

/-- Only actual retention is needed inside the opening. -/
theorem live_service : LiveGoal := by
  intro p d j e i v a b r n q f init big shape index
  let u := slot j v n
  intro _ seen stays owners bids' join
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h;omega
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l h index
  have front := front_of_live q f init big shape start last seen stays owners bids'
  exact q.crossed_by f init big l h shape.cover start last seen front join

/-- The earlier physical opportunity test remains sufficient. -/
theorem slot_service : SlotGoal := by
  intro p d j e i v a b r n q f init big shape index service
  let u := slot j v n
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h;omega
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l h index
  have later : v ≤ u := le_self_add.trans start
  have watch := watch_attempt q.hit q.room later last
  have stays := fun k l h => fun (w : Time) s e m (z : Time) next end' =>
    retained_inside watch service.survival (k:=k) (v:=w) (t:=z) l h s e m next end'
  exact live_service q f init big shape index service.outside stays service.owners
    service.bids service.join
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
