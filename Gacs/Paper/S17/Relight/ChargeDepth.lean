module

public import Gacs.Paper.S17.Relight.ChargeGoal
public import Gacs.Paper.S17.Lend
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

/-! §17.2. A retained rear gives the actual observations consumed by Watch and Purge. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- At every link in the rear, the control port reads exactly
the next live member and observes the matching sibling link. -/
theorem rear_seen {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (short : m < delta)
    (date : t ∈ Set.Icc a e.v) (seen : e.exterior r a t) :
    let y := Nineteen.place j.s e.y (behind k dir m)
    let z := Nineteen.place j.s e.y (behind k dir (m+1))
    let u := localView j.portal j.h y t
    observesRear u (!dir) ∧ u.side (!dir) = j.portal.repair (j.h z t) ∧
      supportsAt (Control.cells (j.readControl y t)) (!dir) := by
  let y := Nineteen.place j.s e.y (behind k dir m)
  let z := Nineteen.place j.s e.y (behind k dir (m+1))
  have g := edge.ext short.le
  obtain ⟨valid,eq⟩ := edge.port (e:=e) short
  have main := q.standing_life cover g date seen
  have peer := q.standing_life cover (edge.ext (Nat.succ_le_of_lt short)) date seen
  rw [← eq] at peer
  have ne : ¬endCell (!dir) (j.occupant y t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y (behind k dir m)) t).toHead = _
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (behind k dir m:ℤ) < j.s.Q; have := g.1; omega)]
    exact valid
  have link := q.bond f g.1 main peer ne
  have valid := main.tests _ ⟨date.1,le_rfl⟩
  obtain ⟨pair,read⟩ := Seventeen.actual_pair (portal:=j.portal) (fun _ => rfl)
    j.ground valid link
  rw [eq] at read
  refine ⟨⟨pair,ne⟩,read,⟨?_,?_⟩,fun _ => ?_⟩
  · exact pair.1
  · exact pair.2
  change ((localView j.portal j.h y t).side (!dir)).kind = .member
  rw [show (localView j.portal j.h y t).side (!dir) = _ from read]
  exact seen _ (edge.ext (Nat.succ_le_of_lt short)) t ⟨date.1,le_rfl⟩



/-- The physical bond behind any member of the rear, up to and including the last
one whose depth is lent. -/
theorem rear_tie {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (short : m ≤ delta)
    (date : t ∈ Set.Icc a e.v) (seen : e.exterior r a t) :
    let y := Nineteen.place j.s e.y (behind k dir m)
    let z := Nineteen.place j.s e.y (behind k dir (m+1))
    Gap15.neighborsAt j.A y (!dir) t ∧ near j.A y (!dir) = z ∧
      member j.A y t ∧ member j.A z t ∧ guard j.A.M j.A.h y t true := by
  have g := edge.ext short
  obtain ⟨valid,eq⟩ := edge.port_far (e:=e) short
  have main := q.standing_life cover g date seen
  have peer := q.standing_life cover (edge.ext_far (Nat.succ_le_succ short)) date seen
  have there := peer.live _ ⟨date.1,le_rfl⟩
  rw [← eq] at peer
  have ne : ¬endCell (!dir) (j.occupant (Nineteen.place j.s e.y (behind k dir m)) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y (behind k dir m)) t).toHead = _
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (behind k dir m:ℤ) < j.s.Q; have := g.1; omega)]
    exact valid
  exact ⟨q.bond f g.1 main peer ne,eq,main.live _ ⟨date.1,le_rfl⟩,there,
    main.tests _ ⟨date.1,le_rfl⟩⟩

/-- Every member behind the facing position is tested and braced on both sides. -/
theorem rear_held {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (short : m < delta)
    (date : t ∈ Set.Icc a e.v) (seen : e.exterior r a t) :
    let z := Nineteen.place j.s e.y (behind k dir (m+1))
    member j.A z t ∧ guard j.A.M j.A.h z t true ∧ braced (neighborsAt j.A z t) := by
  obtain ⟨link,eq,here,there,_⟩ := q.rear_tie f cover edge short.le date seen
  obtain ⟨link₁,eq₁,_,far,test⟩ := q.rear_tie f cover edge (Nat.succ_le_of_lt short) date seen
  have back : near j.A (Nineteen.place j.s e.y (behind k dir (m+1))) (!(!dir)) =
      Nineteen.place j.s e.y (behind k dir m) := by
    have h := Gap15.back_site j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir)
    rw [eq] at h
    exact h
  refine ⟨there,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !dir
  · rw [way]
    exact .inl ⟨link₁,by rw [eq₁]; exact far⟩
  have way' : side = !(!dir) := by cases side <;> cases dir <;> simp_all
  rw [way']
  left
  refine ⟨?_,by rw [back]; exact here⟩
  unfold Gap15.neighborsAt
  rw [back]
  unfold Gap15.neighborsAt at link
  rw [eq] at link
  exact Thirteen.swap _ _ _ link

/-- Two upper periods into the held exterior, none of the rear members announces its
own death. -/
theorem rear_calm {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (short : m < delta)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ e.v) (seen : e.exterior r a t) :
    (j.A.F (j.h (Nineteen.place j.s e.y (behind k dir (m+1))) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.rear_held f cover edge short ⟨lo,hi.trans stop⟩
      (fun n g z d => seen n g z ⟨d.1,d.2.trans hi⟩)) late le_rfl

/-- Actual depth writes on each held rear column give the
backing for the full two-sided service window. The rear lends its depth
from the second upper period on. -/
theorem rear_history {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v) (seen : e.exterior r a t) :
    Backing j.portal j.h (Nineteen.place j.s e.y k) (!dir) (a+2*j.s.high) t := by
  let line := fun n => Nineteen.place j.s e.y (behind k dir n)
  refine ⟨line,by simp [line,behind],?_⟩
  intro m short
  have h := edge.ext short.le
  have live (u) (l : a ≤ u) (w : u ≤ t) :
      (j.A.F (j.h (line m) u)).kind.live := by
    rw [show (j.A.F (j.h (line m) u)).kind = .member from seen _ h u ⟨l,w⟩]
    trivial
  refine ⟨⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
    fun u l w => (j.ground.letters _ (live u (le_self_add.trans l) w)).1,
    fun u l w => q.tested h.1 (cover _ h.1 h.2).2.1 (le_self_add.trans l) (w.trans stop)⟩,?_⟩
  intro u l w
  have past : e.exterior r a u := fun n g z d => seen n g z ⟨d.1,d.2.trans w⟩
  have lock := q.rear_seen f cover edge short ⟨le_self_add.trans l,w.trans stop⟩ past
  have awake := q.rear_calm f cover edge short l (w.trans stop) past
  exact ⟨lends_of_awake (A:=j.A) (fun _ => rfl) lock.1 lock.2.1 awake,lock.2.1⟩

/-- The true rear cannot trigger Purge. The opposite port
then sees a depth beyond the Purge threshold. -/
theorem rear_depth {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v) (seen : e.exterior r a t)
    (late : a+44*j.s.high ≤ t) :
    let y := Nineteen.place j.s e.y k
    let u := j.readControl y t
    supportsAt (Control.cells u) (!dir) ∧ delta < (u.center.2.depth (!dir)).val := by
  have lock := q.rear_seen f cover edge (by decide : 0 < delta)
    ⟨le_self_add.trans late,stop⟩ seen
  have sup := lock.2.2
  rw [show behind k dir 0 = k by simp [behind]] at sup
  have ready : a+2*j.s.high+42*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  exact ⟨sup,(q.rear_history f cover edge stop seen).deep j.writesFace ready le_rfl⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
