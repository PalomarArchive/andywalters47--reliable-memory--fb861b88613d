module

public import Mine.WideInput
public import Mine.Collapse
public import Mine.SeamHue
public import Gacs.Paper.S17.Relight.GrantZero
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

/-! No lip is lost while the pitch beside it keeps its link. The two lips are assumed clean, and the
pitches behind them unloaded, at the last date before the strike. That is a hypothesis here, not a
consequence of the two settled dwells of a capture. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b t u v w T : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- At b, the last date before the damage, both lips are unloaded, unmarked and hold a full mark timer.
The pitch behind each lip is unloaded two dwells earlier, at a. -/
def cleanLips (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → j.standby e.y k b ∧
    loadAt j.fields ⟨near j.A (Nineteen.place j.s e.y k) (!dir),a⟩ = 0

/-- A pitch that is linked to a lip and carries more load than the lip keeps that link up to T, as long
as the outside stands. -/
def firmFaces (e : j.RecoveryWindow) (r : Rims j.s) (a T : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ s ∈ Set.Icc a T,
    j.contact (Nineteen.place j.s e.y k) dir s →
    loadAt j.fields ⟨Nineteen.place j.s e.y k,s⟩ <
      loadAt j.fields ⟨near j.A (Nineteen.place j.s e.y k) dir,s⟩ →
    ∀ t ∈ Set.Icc s T, e.planted r a t → j.contact (Nineteen.place j.s e.y k) dir t

/-- While a lip is at age zero, a cell beside it on the side away from the centre is in the first half
of its period. -/
def youngFaces (e : j.RecoveryWindow) (r : Rims j.s) (b T : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ u w, b < w → w ≤ T →
    PhysicalRead j.A (Nineteen.place j.s e.y k) u w →
    let z := j.readControl (Nineteen.place j.s e.y k) u
    (Control.cells z).center.age.on = 0 →
      Matched (Control.cells z).center ((Control.cells z).side dir) dir →
      Thirteen.ahead (Control.cells z).center ((Control.cells z).side dir) →
      2*((Control.cells z).side dir).age.on < j.s.U

/-- The pitch behind a lip belongs to the outside. -/
theorem behind_lip {dir : Bool} (edge : mouth (j:=j) r k dir) :
    ∃ n, flank (j:=j) r n ∧ near j.A (Nineteen.place j.s e.y k) (!dir) = Nineteen.place j.s e.y n := by
  obtain ⟨l,h,at'⟩ := edge
  have := r.le
  cases dir
  · simp only [Bool.false_eq_true,ite_false] at at'
    subst at'
    exact ⟨r.R+1,⟨by omega,by omega⟩,(j.pitch_next _ _).1⟩
  simp only [ite_true] at at'
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  exact ⟨m,⟨by omega,by omega⟩,(j.pitch_next _ m).2⟩

/-- Among two matched ports at age zero, a backward correction needs an outward cell in the second
half of its period. -/
theorem rising_ahead {s : Level} {z : Ten.Input (Control.S s)}
    (ports : ∀ r, Matched (Control.cells z).center ((Control.cells z).side r) r →
      Thirteen.ahead (Control.cells z).center ((Control.cells z).side r) →
      2*((Control.cells z).side r).age.on < s.U ∨
        commonOn (Control.cells z).center ((Control.cells z).side r))
    (start : (Control.cells z).center.age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead z) z.center.2.depth) : z.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,_,h⟩ := outer_port (x:=(Control.cells z).center) (y:=(Control.cells z).side)
    (fun k => (both k).2)
  have up : 0 < jump z.center.2.raise (Control.cells z).center ((Control.cells z).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have lift : ∃ n : ℕ, offset (Control.cells z).center.age ((Control.cells z).side r).age = n := by
    rcases ports r (both r).2 h with young|com
    · refine ⟨((Control.cells z).side r).age.on,?_⟩
      have o := delta_liftOn (Chain.represents_self (Control.cells z).center)
        (Chain.represents_self ((Control.cells z).side r)) (by omega) (by omega)
      rw [o]
      omega
    refine ⟨0,?_⟩
    have eq : (Control.cells z).center.age = ((Control.cells z).side r).age := by
      apply on_injective
      rcases com with ⟨_,l,_⟩|⟨b,_⟩
      · omega
      exact False.elim (lt_asymm h b)
    exact (offset_zero _ _).mpr eq
  obtain ⟨n,eq⟩ := lift
  rw [jump,eq,signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega

/-- A covered read of a higher load, at a member with an unloaded linked side, is a link on the other
side to a higher load. -/
theorem higher_front {x : ℤ} {dir : Bool} (run : MemberRun j.A x a t)
    (date : w ∈ Set.Icc a t) (inner : ∀ s, ¬endCell s (j.markAt x w).toHead)
    (shut : ¬anyExposed (readAt j.fields x w)) (high : Fourteen.higher (readAt j.fields x w))
    (rear : loadAt j.fields ⟨near j.A x (!dir),w⟩ = 0) :
    j.contact x dir w ∧ loadAt j.fields ⟨x,w⟩ < loadAt j.fields ⟨near j.A x dir,w⟩ := by
  have m : (j.A.F (j.A.h x w)).kind = .member := run.live w date
  have pair (s) : paired (repairCells (readAt j.fields x w)) s := by
    by_contra no
    exact shut ⟨s,(member_exposed _ _ m).mpr ⟨no,inner s⟩⟩
  have link (s) : j.contact x s w := read_link (pair s)
  have port (s) : (readAt j.fields x w).side s = j.fields.repair (j.A.h (near j.A x s) w) := by
    have addr : (Gap15.Fields.nearby (A:=j.A) x w).adjacent s = true := (pair s).1
    change j.fields.repair ((Gap15.Fields.nearby (A:=j.A) x w).side s) = _
    rw [Gap15.contactSite (A:=j.A) addr]
  obtain ⟨s,_,more⟩ := high
  rw [port s] at more
  change loadAt j.fields ⟨x,w⟩ < loadAt j.fields ⟨near j.A x s,w⟩ at more
  by_cases eq : s = dir
  · subst eq
    exact ⟨link s,more⟩
  have ne : s = !dir := by cases s <;> cases dir <;> simp_all
  rw [ne,rear] at more
  omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem inner_lip {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (date : u ∈ Set.Icc a e.v) (seen : e.planted r a u) (s : Bool) :
    ¬endCell s (j.markAt (Nineteen.place j.s e.y k) u).toHead := by
  have ext := edge.protected.1
  have id := q.still_at f ext.1 (q.standing cover ext date seen)
  have on : k < (p.lev j.n).Q := ext.1
  have l := edge.1
  have h : r.R+45 ≤ (p.lev j.n).Q := edge.2.1
  have at' := edge.2.2
  have cut := r.le
  unfold endCell index
  rw [id,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega)]
  cases s <;> cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] at at' ⊢ <;> omega

/-- A marked lip is linked to the pitch beside it. -/
theorem marked_linked {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (clean : e.cleanLips r a b) (firm : e.firmFaces r a T)
    (date : u ∈ Set.Icc b T) (stop : T ≤ e.v) (short : T ≤ v+60000000*j.s.high)
    (span : T ≤ b+((1549000:ℕ):Time)*j.s.high) (seen : e.planted r a u)
    (hot : (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).decaying = true) :
    j.contact (Nineteen.place j.s e.y k) dir u := by
  let y := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have run := q.standing cover ext ⟨ab.trans date.1,date.2.trans stop⟩ seen
  obtain ⟨⟨load,old,timer⟩,rear⟩ := clean k dir edge
  have sub (w) (h : w ∈ Set.Icc a u) : e.planted r a w := fun n o t z => seen n o t ⟨z.1,z.2.trans h.2⟩
  have dry : ∀ w ∈ Set.Icc a u, ¬((j.fields.repair (j.h y w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h y w)).age.val) := fun w h bad => by
    have same : (j.fields.repair (j.h y w)).age.on = (stateRow j.r j.h e.y w k).age.on :=
      congrArg (fun c => c.age.on) (j.fields.actor (j.h y w))
    have := q.age_through_budget cover ext ⟨h.1,(h.2.trans date.2).trans stop⟩
      ((h.2.trans date.2).trans short) (sub w h)
    rcases q.exterior_calm cover ext ⟨h.1,(h.2.trans date.2).trans stop⟩ (sub w h) with still|⟨_,bare⟩
    · have := bad.2
      have := on_still still (j.fields.repair (j.h y w)).age
      omega
    have mark : (j.fields.repair (j.h y w)).doomed = (stateRow j.r j.h e.y w k).doomed :=
      congrArg (fun c => c.doomed) (j.fields.actor (j.h y w))
    exact Bool.noConfusion (bare.symm.trans (mark.symm.trans bad.1))
  by_contra apart
  obtain ⟨s,z,hit,when₀,shut,high⟩ : ∃ s z, PhysicalRead j.A y s z ∧ z ∈ Set.Ioc b u ∧
      ¬anyExposed (readAt j.fields y s) ∧ Fourteen.higher (readAt j.fields y s) := by
    by_contra! calm
    have cold := (clean_hold (run.during ab date.1 le_rfl) (date.2.trans span) load old timer
      (fun w h => dry w ⟨ab.trans h.1,h.2⟩) (fun s z hit h shut high => calm s z hit h shut high)).2
    exact Bool.noConfusion (cold.symm.trans hot)
  have first : a ≤ s := by
    have h : a+j.s.high < s+j.s.high := by
      refine lt_of_le_of_lt ?_ (when₀.1.trans hit.short)
      rw [←q.land.near,two_mul]
      exact add_le_add_right le_self_add _
    exact (lt_of_add_lt_add_right h).le
  have on : s ∈ Set.Icc a u := ⟨first,hit.before.le.trans when₀.2⟩
  obtain ⟨n,out,eq⟩ := behind_lip (e:=e) edge
  have col := q.standing cover out ⟨on.1,(on.2.trans date.2).trans stop⟩ (sub s on)
  have free : loadAt j.fields ⟨near j.A y (!dir),s⟩ = 0 := by
    have down := col.falls j.clearClock
    rw [←eq] at down
    exact Nat.eq_zero_of_le_zero (down.trans rear.le)
  have link := higher_front (dir:=dir) run on
    (q.inner_lip f cover edge ⟨on.1,(on.2.trans date.2).trans stop⟩ (sub s on)) shut high free
  exact apart (firm k dir edge s ⟨on.1,on.2.trans date.2⟩ link.1 link.2 u ⟨on.2,date.2⟩ seen)

/-- Both tests at the two faces, up to any date T within 1,549,000 dwells of the strike. -/
theorem mouth_of_firm (f : funded j.s) (cover : e.contained r) (clean : e.cleanLips r a b)
    (firm : e.firmFaces r a T) (young : e.youngFaces r b T) (stop : T ≤ e.v)
    (short : T ≤ v+60000000*j.s.high) (span : T ≤ b+((1549000:ℕ):Time)*j.s.high) :
    e.safeMouth r v a b T := by
  intro k dir edge u w bw wT act seen
  let y := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have uT : u ≤ T := act.before.le.trans wT
  have au : a ≤ u := by
    have h : a+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt ?_ (bw.trans act.short)
      rw [←q.land.near,two_mul]
      exact add_le_add_right le_self_add _
    exact (lt_of_add_lt_add_right h).le
  have run := q.standing cover ext ⟨au,uT.trans stop⟩ seen
  constructor
  · intro start sync _
    refine rising_ahead ?_ start sync
    intro s fit far
    by_cases eq : s = dir
    · subst eq
      exact .inl (young k s edge u w bw wT act start fit far)
    have ne : s = !dir := by cases s <;> cases dir <;> simp_all
    subst ne
    right
    obtain ⟨n,out,eq'⟩ := behind_lip (e:=e) edge
    have col := q.standing cover out ⟨au,uT.trans stop⟩ seen
    have link := q.bond f ext.1 run (by rw [eq']; exact col)
      (q.inner_lip f cover edge ⟨au,uT.trans stop⟩ seen (!dir))
    have port := (j.contact_at (r:= !dir) (run.live u ⟨au,le_rfl⟩)
      (by rw [eq']; exact col.live u ⟨au,le_rfl⟩) (run.tests u ⟨au,le_rfl⟩)).2
    have view : (Control.cells (j.readControl y u)).side (!dir) =
        j.occupant (near j.A y (!dir)) u := congrArg (fun c => c.2.core.val) port
    rw [view]
    have low := (seen n out u ⟨au,le_rfl⟩).2
    refine common_on (Thirteen.link_facts _ _ _ link).1 ?_ (by rw [eq']; exact low)
    have up : 0 < j.s.U-1 := by
      have := Fifteen.long_age j.s
      omega
    exact lt_of_eq_of_lt start up
  intro late dying one hot bare
  have bu : b ≤ u := by
    have h : b+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt ?_ (late.trans act.short)
      exact add_le_add q.land.drySide.le (by
        simpa using mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 109) (zero_le (a:=j.s.high)))
    exact (lt_of_add_lt_add_right h).le
  have link := q.marked_linked f cover edge clean firm ⟨bu,uT⟩ stop short span seen hot
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
    (run.tests u ⟨au,le_rfl⟩) link).1
  exact bare.2.1 ⟨pair.1,pair.2⟩

/-- The outside of the opening stays planted up to T. -/
theorem planted_of_firm (f : funded j.s) (lane : e.Lane r) (clean : e.cleanLips r a b)
    (firm : e.firmFaces r a T) (young : e.youngFaces r b T)
    (short : T ≤ v+60000000*j.s.high) (span : T ≤ b+((1549000:ℕ):Time)*j.s.high) :
    e.planted r a T :=
  through_slots q f lane short
    (q.mouth_of_firm f lane.cover clean firm young (short.trans q.room.le) short span)

/-- The date used by LateSeedL is in range. -/
theorem planted_seed (f : funded j.s) (lane : e.Lane r) (clean : e.cleanLips r a b)
    (firm : e.firmFaces r a (slot j v 17+3700*j.s.high))
    (young : e.youngFaces r b (slot j v 17+3700*j.s.high)) :
    e.planted r a (slot j v 17+3700*j.s.high) := by
  have eq : slot j v 17+3700*j.s.high = v+975265*j.s.high := by
    unfold slot
    push_cast
    ring
  refine q.planted_of_firm f lane clean firm young ?_ ?_
  · rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [eq]
  refine (add_le_add_left q.land.room _).trans ?_
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end Urgent
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.mouth_of_firm
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.planted_seed
