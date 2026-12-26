module

public import Reach22.Glimpse

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

/-- Different sector pitches may be seen at different dates. -/
def Sightings (j : MachineStage g) (o : ℤ) (a t : Time) : Prop :=
  ∀ k, k < j.s.Q → ∀ D, sector j.s o (pitch j o k) D →
    ∃ s ∈ Set.Icc a t, belonging j.A o (pitch j o k) s

/-- Roll the observation tests to max u z on the actual dry band. -/
theorem sightTests (dry : Coverage (g:=g) j o a t) (paid : 4*j.s.high ≤ a)
     (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    j.watchedRow o u v := by
  intro m site
  have floor := paid.trans start
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro y near z h l
  have test := dry.front (start.trans (le_max_left u z))
    (max_le (length.trans done) (l.trans done)) (floor.trans (le_max_left u z)) le_self_add m site
  exact test.test y near z (max_lt h (lt_add_of_pos_right z (mul_pos (by norm_num)
    (j.M.P.pos.trans_le j.M.P.ordered)))) (le_max_right _ _)

structure SightWindow (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  seen : Sightings j o (a+14000000000*j.s.high) t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  room : a+14000000000*j.s.high ≤ t
  young : ∀ v ∈ Set.Icc a (a+14000000000*j.s.high),
    ∀ x, belonging j.A o x v → j.PaidExit x v


namespace SightWindow
variable (W : SightWindow (g:=g) j o a t)
include W

theorem tested (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    j.watchedRow o u v :=
  sightTests W.dry W.floor start length done

theorem zone (area : sector j.s o y D) (au : a ≤ u) (uv : u ≤ v)
    (room : v ≤ a+14000000000*j.s.high) (span : v ≤ u+11000000000*j.s.high) :
    Zone (g:=g) j o y D u v := by
  obtain ⟨k,ok,place⟩ := locatedSite (i:=0) area (by decide)
  change (Locus.ray j.s y D).place 0 = _ at place
  rw [ray_zero] at place
  have stop := room.trans W.room
  constructor
  · rw [place] at area ⊢
    exact surveyOfCoverage W.dry W.floor W.spent ok area au uv stop span
  · intro i hi
    obtain ⟨m,good,atM⟩ := locatedSite area hi
    rw [atM]
    exact W.tested au uv stop _ good
  exact fun _ _ z h => W.young z ⟨au.trans h.1,h.2.trans room⟩ _

theorem force (outer : sector j.s o y D)
    (inner : sector j.s o (site j y D 1) D)
    (floor : a+3320000000*j.s.high ≤ v) (roof : v ≤ a+9500000000*j.s.high)
    (member : belonging j.A o y v) :
    belonging j.A o (site j y D 1) v ∧ j.contact y D v := by
  have av := le_self_add.trans floor
  obtain ⟨x,eq⟩ := exists_add_of_le floor
  let z := a+x
  have cut : z+3320000000*j.s.high = v := by
    unfold z
    rw [add_right_comm _ x,←eq]
  have funds := Sprout.funds j
  have bound : v+4000000000*j.s.high ≤ a+14000000000*j.s.high := by
    apply (add_le_add_left roof _).trans
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨k,pos,e⟩ := locatedSite outer (by decide : 1 ≤ 120)
  rw [e] at inner
  obtain ⟨s,spanS,alive⟩ := W.seen k pos D inner
  obtain ⟨r,vr,late,act⟩ :=
    Slices.earlier (Slices.prefix (surveyOfCoverage W.dry W.floor W.spent pos inner) spanS.2)
      (j.slice_bound funds) alive av (bound.trans spanS.1)
  rw [←e] at act
  have span : r ≤ z+11000000000*j.s.high := by
    apply late.trans
    rw [←cut,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have zone := W.zone outer (show a ≤ z from le_self_add) ((le_self_add.trans cut.le).trans vr.le)
    (late.trans bound) span
  have low := (warmCharge j.s z 44).trans ((paidBefore j.s z le_rfl).trans cut.le)
  obtain ⟨n,proof⟩ := zone.tests.classify (j.protocol funds) j.clearClock
    j.orders (i:=1) (by decide) (((geared j.s z).trans_le low).trans vr) le_rfl act
  have cnt := proof.limited
  change n ≤ 1+43 at cnt
  have use := inwardPaid (i:=0) zone (by omega) le_rfl proof v
    ⟨(paidBefore _ _ (by omega)).trans cut.le,vr.le⟩
  simpa only [site,ray_zero] using use (by simpa only [site,ray_zero] using member)

/-- Price one physical tip independently. Three consecutive upper
dwells in place absorb an opening call before we use inward support. -/
theorem visit (side : sector j.s o y D) :
    ∃ w, a+3320000000*j.s.high ≤ w ∧ w+3*j.s.high ≤ a+6600000000*j.s.high ∧
      ∀ z ∈ Set.Icc w (w+3*j.s.high), belonging j.A o y z := by
  let l := a+3320000000*j.s.high
  let r := l+3250000000*j.s.high
  let e := a+6600000000*j.s.high
  have last : r+3*j.s.high ≤ e := by
    unfold r l e
    rw [add_assoc,←add_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨k,grid,eq⟩ := locatedSite (i:=0) side (by decide)
  simp only [site,ray_zero] at eq
  have funds := Sprout.funds j
  have span : e+4000000000*j.s.high ≤ a+11000000000*j.s.high := by
    unfold e
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have end' : a+11000000000*j.s.high ≤ a+14000000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have sk : sector j.s o (pitch j o k) D := eq ▸ side
  obtain ⟨s,spanS,alive⟩ := W.seen k grid D sk
  obtain ⟨v,after,stop,mem⟩ := Slices.earlier
    (Slices.prefix (surveyOfCoverage W.dry W.floor W.spent grid sk) spanS.2)
    (j.slice_bound funds) alive (show a ≤ e from le_self_add)
    (span.trans (end'.trans spanS.1))
  have wall := W.zone side le_rfl (le_self_add.trans after.le)
    (stop.trans (span.trans end')) (stop.trans span)
  rw [←eq] at mem
  have paid := visitFull wall.tests (j.protocol funds) j.writes j.clearClock j.orders
    (3*j.s.high) mem
  have pos := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  change 0 < (j.s.high:ℝ) at pos
  have bound : ENNReal.ofReal (3200000000*(j.s.high:ℝ) + 89*((3*j.s.high:Time):ℝ)) <
      volume (Set.Ioc (l:ℝ) (r:ℝ)) := by
    unfold r
    rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    push_cast
    linarith
  have ext : ¬ Set.Ioc (l:ℝ) (r:ℝ) ⊆ leads (3*j.s.high) (misses j.A o y a v) :=
    fun sub => bound.not_ge ((measure_mono sub).trans paid)
  obtain ⟨q,range,ok⟩ := Set.not_subset.mp ext
  have nq := (NNReal.coe_nonneg _).trans range.1.le
  have qv := Real.coe_toNNReal _ nq
  have lq : l < q.toNNReal := NNReal.coe_lt_coe.mp (by rw [qv];exact range.1)
  have qr : q.toNNReal ≤ r := NNReal.coe_le_coe.mp (by rw [qv];exact range.2)
  have right := (add_le_add_left qr (3*j.s.high)).trans last
  refine ⟨_,lq.le,right,?_⟩
  intro z h
  by_contra miss
  apply ok
  refine ⟨z,⟨⟨NNReal.coe_lt_coe.mpr ((le_self_add.trans_lt lq).trans_le h.1),
    NNReal.coe_le_coe.mpr (h.2.trans (right.trans after.le))⟩,by simpa using miss⟩,?_,?_⟩
  · simpa only [qv] using NNReal.coe_le_coe.mpr h.1
  simpa only [NNReal.coe_add,qv] using NNReal.coe_le_coe.mpr h.2

end SightWindow

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

