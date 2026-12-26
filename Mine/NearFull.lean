module

public import Finish.Pair
public import Mine.EndSite
public import Mine.TipIsland
public import Mine.SeamDuel
public import Mine.SeamYoung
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

/-! Strikes near an end of the row, once every seat is held through one slot. A block of at most 21 pitches
between an open pair and a true end of the row does not last, so that pair has met. What is left is an open
pair with at least 22 pitches on each side. If the opening itself reaches the end there is no such pair, and
the row is lit. No marker rule is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k m : ℕ} {a t : Time}

theorem near_step_back (j : Stage p d) (x : ℤ) (k n : ℕ) (h : n ≤ k) :
    stepTo j.A (Seventeen.baseAt j.A x k) false n = Seventeen.baseAt j.A x (k-n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    have next : Gap15.near j.A (Seventeen.baseAt j.A x (k+1)) false = Seventeen.baseAt j.A x k := by
      simp [Gap15.near,Ten.shift,Seventeen.baseAt]
      ring
    rw [stepTo,next,ih k (by omega)]
    congr 1
    omega

/-- A block 0..k of at most 21 pitches cannot stay cut off for 308 dwells. -/
theorem near_no_stub_left (safe : j.watchedRow x a t) (narrow : k ≤ 20) (on : k+1 < j.s.Q)
    (long : a+308*j.s.high ≤ t)
    (stay : MemberRun j.A (Seventeen.baseAt j.A x k) a t)
    (inner : ∀ u ∈ Set.Icc a t, ¬endCell true (atCell j.A ⟨Seventeen.baseAt j.A x k,u⟩).toHead)
    (tip : ∀ u ∈ Set.Icc a t, endCell false (atCell j.A ⟨Seventeen.baseAt j.A x 0,u⟩).toHead)
    (cut : ∀ u ∈ Set.Icc a t, ¬joint j.A x u k) : False := by
  have up : Gap15.near j.A (Seventeen.baseAt j.A x k) (!false) = Seventeen.baseAt j.A x (k+1) := by
    simp [Gap15.near,Ten.shift,Seventeen.baseAt]
    ring
  refine absurd (stub_recent (A:=j.A) (j:=false) (n:=k) (actualPurge j) j.ground
    (actualStrict j).watch (by unfold delta; omega) (stay.during le_self_add ?_ le_rfl).run ?_ ?_ ?_
    (fun u au ut => inner u ⟨au,ut⟩) (fun u au ut => stay.live u ⟨au,ut⟩)) (not_lt.mpr long)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  · intro i hi u au ut v vu uv
    rw [near_step_back j x k i hi]
    refine (safe _ (by omega)).test _ (.inl rfl) v ?_ (vu.trans ut)
    have av : a < v := lt_of_add_lt_add_right (au.trans_lt uv)
    exact av.trans_le le_self_add
  · intro u au ut _
    rw [near_step_back j x k k le_rfl,Nat.sub_self]
    exact tip u ⟨au,ut⟩
  intro u au ut link
  rw [up] at link
  exact cut u ⟨au,ut⟩ link

/-- The mirror statement for the block k+1..Q-1. -/
theorem near_no_stub_right (safe : j.watchedRow x a t) (narrow : j.s.Q ≤ k+22) (on : k+1 < j.s.Q)
    (long : a+308*j.s.high ≤ t)
    (stay : MemberRun j.A (Seventeen.baseAt j.A x (k+1)) a t)
    (inner : ∀ u ∈ Set.Icc a t, ¬endCell false (atCell j.A ⟨Seventeen.baseAt j.A x (k+1),u⟩).toHead)
    (tip : ∀ u ∈ Set.Icc a t, endCell true (atCell j.A ⟨Seventeen.baseAt j.A x (j.s.Q-1),u⟩).toHead)
    (cut : ∀ u ∈ Set.Icc a t, ¬joint j.A x u k) : False := by
  obtain ⟨n,hn⟩ : ∃ n, k+1+n = j.s.Q-1 := ⟨j.s.Q-1-(k+1),by omega⟩
  have down : Gap15.near j.A (Seventeen.baseAt j.A x (k+1)) (!true) = Seventeen.baseAt j.A x k := by
    simp [Gap15.near,Ten.shift,Seventeen.baseAt]
    ring
  refine absurd (stub_recent (A:=j.A) (j:=true) (n:=n) (actualPurge j) j.ground
    (actualStrict j).watch (by unfold delta; omega) (stay.during le_self_add ?_ le_rfl).run ?_ ?_ ?_
    (fun u au ut => inner u ⟨au,ut⟩) (fun u au ut => stay.live u ⟨au,ut⟩)) (not_lt.mpr long)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  · intro i hi u au ut v vu uv
    rw [step_pitch]
    refine (safe _ (by omega)).test _ (.inl rfl) v ?_ (vu.trans ut)
    have av : a < v := lt_of_add_lt_add_right (au.trans_lt uv)
    exact av.trans_le le_self_add
  · intro u au ut _
    rw [step_pitch,hn]
    exact tip u ⟨au,ut⟩
  intro u au ut link
  rw [down] at link
  exact cut u ⟨au,ut⟩ (Thirteen.swap _ _ _ link)

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {i n : ℕ} {v b u s w : Time} {r : Rims j.s}

/-- No struck pitch lies outside the opening. Weaker than the library's `contained`, which also asks for 22
pitches of room and so has no opening of 21 pitches at a struck end cell. -/
def nearClear (e : j.RecoveryWindow) (r : Rims j.s) : Prop :=
  ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → ¬e.scar k

theorem contained.near_clear (cover : e.contained r) : e.nearClear r :=
  fun k on out => (cover k on out).2.1

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem near_standing (cover : e.nearClear r) (g : flank (j:=j) r k)
    (h : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    MemberRun j.A (Nineteen.place j.s e.y k) a t :=
  ⟨j.ground,h.1,fun _ date => (seen _ g _ date).1,fun _ date =>
    q.tested g.1 (cover _ g.1 g.2) date.1 (date.2.trans h.2)⟩

theorem near_joint (f : funded j.s) (cover : e.nearClear r)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    joint j.A e.y t k := by
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  have main := q.near_standing cover l date seen
  have peer := q.near_standing cover h date seen
  rw [← (j.pitch_next e.y k).1] at peer
  have ne : ¬endCell true (j.occupant (Nineteen.place j.s e.y k) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
    rw [index,q.still_at f l.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; omega)]
    omega
  have jnt := q.bond f l.1 main peer ne
  unfold Gap15.neighborsAt at jnt
  rw [(j.pitch_next e.y k).1] at jnt
  exact jnt

theorem near_age (cover : e.nearClear r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total t b with pre|late
  · have age := q.initial_age ⟨date.1,pre⟩ ext.1
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2)).first
  have all := q.near_standing cover ext date seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age (i+1)).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point l).1,(g.point l).2.1⟩).2
      have h := (on_upper m).resolve_right (fun q => lt.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y t k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n at end'
  have start := q.initial_age ⟨ab,le_rfl⟩ ext.1
  have := q.core.size
  omega

/-- In a late window a pitch outside the opening is never read near the start of the window. -/
theorem near_deep (cover : e.nearClear r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) :
    Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (stateRow j.r j.h e.y t k).age.on := by
  rcases q.deep with still|deep
  · exact .inl still
  right
  have size := q.core.size
  have first (w : Time) (h : w ∈ Set.Icc a b) : j.s.Q ≤ (stateRow j.r j.h e.y w k).age.on := by
    have stop := q.land.drySide.le.trans (le_self_add (a:=v) (b:=60000000*j.s.high))
    have low := deep w ⟨h.1,h.2.trans stop⟩
    have spread := pitch_distanceOn (n:=j.s.Q) (q.land.base _ h).1.2.1 ext.1 i
      (Nat.lt_of_succ_lt q.core.inner.2) (by have := ext.1; omega) (by have := q.core.inner.2; omega)
    omega
  rcases le_total t b with pre|late
  · have := first t ⟨date.1,pre⟩
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2)).first
  have all := q.near_standing cover ext date seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have down (i : ℕ) (l : i ≤ g.n) : (age 0).on ≤ (age i).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age i).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point (Nat.le_of_succ_le l)).1,(g.point (Nat.le_of_succ_le l)).2.1⟩).2
      have h := (on_lower m).resolve_right (fun q => lt.ne q.2)
      omega
  have end' := down g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y b k).age.on ≤ (stateRow j.r j.h e.y t k).age.on+g.n at end'
  have start := first b ⟨ab,le_rfl⟩
  omega

theorem near_ages (cover : e.nearClear r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U ∧
      (Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (stateRow j.r j.h e.y t k).age.on) :=
  ⟨q.near_age cover ext date short seen,q.near_deep cover ext date short seen⟩

/-- A pitch that stands since a is not marked in the last 2Q ages up to the deadline. -/
theorem run_dry (on : k < j.s.Q) (run : MemberRun j.A (Seventeen.baseAt j.A e.y k) a t)
    (short : t ≤ v+60000000*j.s.high) :
    ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val) := by
  rintro ⟨doom,old⟩
  have mark : (stateRow j.r j.h e.y t k).doomed = true :=
    (congrArg (fun c => c.doomed) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).symm.trans doom
  have same : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val = (stateRow j.r j.h e.y t k).age.val :=
    congrArg (fun c => c.age.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))
  have base (w : Time) (h : w ∈ Set.Icc a b) : j.s.Q ≤ tailRoom (stateRow j.r j.h e.y w k) :=
    serene.tail ((q.land.base w h).1.2.2 k on).1.2 (q.initial_age h on)
  have size := q.core.size
  have low : (stateRow j.r j.h e.y t k).age.val + 2*j.s.Q < j.s.U := by
    rcases le_total t b with pre|late
    · exact tail_dry (n:=0) (base t ⟨run.first,pre⟩) (show 0 < j.s.Q by omega) mark
    have ab : a ≤ b := le_self_add.trans q.land.near.le
    have rest := run.during ab late le_rfl
    obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite _ _ rest.first
    have span : t ≤ b+60000020*j.s.high := by
      have h := short.trans (add_le_add_left q.land.room _)
      rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
      exact h
    have ticks := full_grid g rest (limits j.s).2.2.2.2 span
    have cost := j.spent_run rest g (fun z => tailRoom z.core.val) tail_paid
    change tailRoom (stateRow j.r j.h e.y b k) ≤ tailRoom (stateRow j.r j.h e.y t k)+g.n at cost
    exact tail_dry (n:=g.n) ((base b ⟨ab,le_rfl⟩).trans cost) (show g.n < j.s.Q by omega) mark
  omega

theorem near_dry (cover : e.nearClear r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) :
    ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val) :=
  q.run_dry ext.1 (q.near_standing cover ext date seen) short
end Urgent

/-- One slot in which every seat of the row is held, with its own address. The flanks are the
surviving pitches. No distance from the ends is asked for. -/
structure NearHeld (e : j.RecoveryWindow) (r : Rims j.s) (a u : Time) : Prop where
  outside : e.planted r a (j.warmEnd u r)
  kept : Retained j.A e.y (purged j.A u) (j.warmEnd u r)
  full : e.occupied (purged j.A u) (j.warmEnd u r)

/-- A calm slot with the library's margins is one. -/
theorem Calm.near_held {r₀ : Rims j.s} (q : e.Remaining i v a b r₀) (f : funded j.s) (shape : e.Lane r)
    (index : n < 1100) (c : e.Calm r a (slot j v n))
    (full : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    e.NearHeld r a (slot j v n) := by
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h; omega
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l h index
  have stay : Chain.stays j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) := by
    by_contra no
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing no
    exact c.held k low high ⟨w,date,sw,gone,old⟩
  exact ⟨c.outside,q.toUrgent.ridge_held f shape.l shape.h shape.cover (le_self_add.trans start) last
    c.outside stay,full⟩

/-- Slot dates for every opening, up to 42 pitches at an end, on the first 1000 slots. -/
theorem near_dates (v : Time) (index : n < 1000) :
    v+45490*j.s.high ≤ slot j v n ∧ j.warmEnd (slot j v n) r ≤ v+60000000*j.s.high := by
  have width : (r.length:Time) ≤ 42 := by exact_mod_cast r.ends
  have high : (n:Time) ≤ 999 := by exact_mod_cast (by omega : n ≤ 999)
  have tail : j.serviceTail r ≤ 179*j.s.high := by
    unfold serviceTail
    split
    · exact le_rfl
    exact zero_le
  refine ⟨le_self_add,?_⟩
  rw [warmEnd]
  change v+45490*j.s.high+n*(54475*j.s.high)+5700*j.s.high+
    (r.length:Time)*(2174*j.s.high)+2772*j.s.high+(j.serviceTail r+170*j.s.high) ≤ _
  calc
    _ ≤ v+45490*j.s.high+999*(54475*j.s.high)+5700*j.s.high+
      42*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+170*j.s.high) := by gcongr
    _ = v+54566144*j.s.high := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

namespace NearHeld
variable (g : e.NearHeld r a u)
include g

theorem placed (date : t ∈ Set.Icc (purged j.A u) (j.warmEnd u r)) (on : m < j.s.Q) :
    (Seventeen.row j.A e.y t m).kind = .member ∧ (Seventeen.row j.A e.y t m).addr.val = (m:ℤ) :=
  ⟨(g.full m on).live t date,g.kept.aligned m on t date.1 date.2 ((g.full m on).live t date)⟩

/-- A pair with at most 21 pitches between it and an end meets in time. -/
theorem meets (safe : j.watchedRow e.y (purged j.A u) (j.warmEnd u r))
    (room : purged j.A u+349*j.s.high ≤ j.warmEnd u r) (on : k+1 < j.s.Q)
    (near : k ≤ 20 ∨ j.s.Q ≤ k+22) :
    ∃ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high), joint j.A e.y w k := by
  by_contra! cut
  have sum : purged j.A u+41*j.s.high+308*j.s.high = purged j.A u+349*j.s.high := by ring
  have open' : purged j.A u ≤ purged j.A u+41*j.s.high := le_self_add
  have mid : purged j.A u+41*j.s.high ≤ purged j.A u+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have date {w} (hw : w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high)) :
      w ∈ Set.Icc (purged j.A u) (j.warmEnd u r) := ⟨open'.trans hw.1,hw.2.trans room⟩
  have name {w} (hw : w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high))
      {m} (hm : m < j.s.Q) :
      Twelve.index (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).toHead = (m:ℤ) := by
    have := (g.placed (date hw) hm).2
    change (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).addr.val = (m:ℤ) at this
    rw [Twelve.index,this,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]
  have pos : 0 < j.s.Q := by omega
  rcases near with c|c
  · refine near_no_stub_left safe' c on sum.le ((g.full k (by omega)).during open' mid room)
      (fun w hw => ?_) (fun w hw => ?_) cut
    · unfold endCell endAddr
      rw [name hw (by omega)]
      change ¬(k:ℤ) = (j.s.Q:ℤ)-1
      omega
    unfold endCell endAddr
    rw [name hw (by omega)]
    simp
  refine near_no_stub_right safe' c on sum.le ((g.full (k+1) on).during open' mid room)
    (fun w hw => ?_) (fun w hw => ?_) cut
  · unfold endCell endAddr
    rw [name hw on]
    change ¬((k+1:ℕ):ℤ) = 0
    omega
  unfold endCell endAddr
  rw [name hw (by omega)]
  change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
  omega
end NearHeld

theorem near_split (len : 1 ≤ r.length) :
    purged j.A u+349*j.s.high+3119*j.s.high ≤ j.observeAt u r := by
  by_cases short : r.length ≤ 21
  · exact warm_split len short
  rw [observeAt,serviceTail,ite_eq_right short]
  change _ ≤ purged j.A u+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+(0+168*j.s.high)
  have two : (2:Time) ≤ (r.length:Time) := by exact_mod_cast (by omega : 2 ≤ r.length)
  calc
    _ = purged j.A u+3468*j.s.high := by ring
    _ ≤ purged j.A u+7288*j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    _ = purged j.A u+2*(2174*j.s.high)+2772*j.s.high+(0+168*j.s.high) := by ring
    _ ≤ _ := by gcongr

/-- Two open pairs of the opening, each with 22 pitches to both ends, are at most 21 apart. So there is
only one. -/
theorem NearHeld.single (g : e.NearHeld r a u) (f : funded j.s)
    (safe : j.watchedRow e.y (purged j.A u) (j.warmEnd u r))
    (room : purged j.A u+349*j.s.high ≤ j.warmEnd u r) (_ : 100 ≤ j.s.Q)
    (kl : r.L ≤ k+1) (kr : k < r.R) (deep : 21 ≤ k ∧ k+23 ≤ j.s.Q)
    (cut : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high), ¬joint j.A e.y w k)
    (on : m+1 < j.s.Q) (nl : r.L ≤ m+1) (nr : m < r.R) (ne : m ≠ k) :
    ∀ t ∈ Set.Icc (purged j.A u+349*j.s.high) (j.warmEnd u r), joint j.A e.y t m := by
  have width := r.middle
  have ends := r.ends
  have inside := r.inside
  unfold delta at width ends
  have sum : purged j.A u+41*j.s.high+308*j.s.high = purged j.A u+349*j.s.high := by ring
  have open' : purged j.A u ≤ purged j.A u+41*j.s.high := le_self_add
  have mid : purged j.A u+41*j.s.high ≤ purged j.A u+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have solo {q m : ℕ} (qm : q < m) (near : m ≤ q+21) (hm : m < j.s.Q)
      (one : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high), ¬joint j.A e.y w q)
      (two : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high), ¬joint j.A e.y w m) :
      False := by
    have on : q+1 < j.s.Q := by omega
    have run := g.full (q+1) on
    refine no_island safe' qm near hm sum.le (run.during open' mid room) ?_ one two
    intro w hw
    have az := open'.trans hw.1
    have zt := hw.2.trans room
    have m := run.live w ⟨az,zt⟩
    exact Spread.here.facing (dir:=false) ⟨m,g.kept.aligned _ on w az zt m⟩ on (Nat.succ_pos _)
  have met : ∃ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high),
      joint j.A e.y w m := by
    by_cases near : m ≤ 20 ∨ j.s.Q ≤ m+22
    · exact g.meets safe room on near
    by_contra! no
    rcases lt_or_gt_of_ne ne with c|c
    · exact solo c (by omega) (by omega) no cut
    exact solo c (by omega) (by omega) cut no
  obtain ⟨w,hw,meet⟩ := met
  intro t ht
  exact g.full.lock f on hw.1 (hw.2.trans ht.1) ht.2 meet

/-- Either every pair is joined over the two observation dwells, or one open pair stays, with at least
22 pitches on each side, and it is the only one. -/
theorem NearHeld.joined_or_seam (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) :
    (∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) ∨
    ∃ k, 21 ≤ k ∧ k+23 ≤ j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
      (∀ t ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y t k) ∧
      ∀ t ∈ Set.Icc (purged j.A u+349*j.s.high) (j.warmEnd u r),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m := by
  have big := q.core.size
  have clip : j.observeAt u r ≤ j.warmEnd u r := by rw [←observe_end]; exact le_self_add
  have split := near_split (j:=j) (u:=u) len
  have open' : purged j.A u+349*j.s.high ≤ j.observeAt u r := le_self_add.trans split
  have lo : a ≤ purged j.A u := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (later.trans le_self_add)))
  have safe := watch_attempt q.hit q.room later last
  have ridge {t} (ht : t ∈ Set.Icc (purged j.A u) (j.warmEnd u r)) {m} (hm : m+1 < j.s.Q)
      (out : m+1 < r.L ∨ r.R ≤ m) : joint j.A e.y t m :=
    q.near_joint f cover hm out ⟨lo.trans ht.1,ht.2.trans (last.trans q.room.le)⟩
      (fun n o w y => g.outside n o w ⟨y.1,y.2.trans ht.2⟩)
  unfold Rims.length at len
  by_cases all : ∀ m, m+1 < j.s.Q → r.L ≤ m+1 → m < r.R →
      ∃ w ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), joint j.A e.y w m
  · left
    intro t ht m hm
    by_cases out : m+1 < r.L ∨ r.R ≤ m
    · exact ridge ⟨le_self_add.trans (open'.trans ht.1),ht.2⟩ hm out
    obtain ⟨w,hw,meet⟩ := all m hm (by omega) (by omega)
    exact g.full.lock f hm hw.1 (hw.2.trans ht.1) ht.2 meet
  right
  push Not at all
  obtain ⟨k,on,kl,kr,apart⟩ := all
  have wide : 21 ≤ k ∧ k+23 ≤ j.s.Q := by
    by_contra near
    obtain ⟨w,hw,meet⟩ := g.meets safe (open'.trans clip) on (by omega)
    exact apart w ⟨hw.1,hw.2.trans open'⟩ meet
  refine ⟨k,wide.1,wide.2,kl,kr,apart,fun t ht m hm ne => ?_⟩
  by_cases out : m+1 < r.L ∨ r.R ≤ m
  · exact ridge ⟨le_self_add.trans ht.1,ht.2⟩ hm out
  exact g.single f safe (open'.trans clip) (by omega) kl kr wide
    (fun w hw => apart w ⟨hw.1,hw.2.trans open'⟩) hm (by omega) (by omega) ne t ht

/-- A joined row is lit. Where the opening reaches a true end, its lip has to be past tick 48 once. -/
theorem NearHeld.lit_of_joined (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (clock : r.L = 0 ∨ r.R = j.s.Q →
      ∀ m, lip (j:=j) r m → 48 < (Seventeen.row j.A e.y (j.observeAt u r) m).age.on)
    (joined : ∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) :
    e.lit v := by
  have big := q.core.size
  have vu : v ≤ u := le_self_add.trans later
  have ready : purged j.A u ≤ j.observeAt u r :=
    le_self_add.trans (after_rounds.trans le_self_add)
  have after := observation_starts (j:=j) (r:=r) vu
  have ends := observe_end (j:=j) (a:=u) (r:=r)
  have short : r.R-r.L ≤ 42 := r.ends
  have inside := r.inside
  have order := r.le
  refine ⟨j.observeAt u r,after,ends.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => cover k on o)
      (fun k on o w h => (g.outside k ⟨on,o⟩ w h).1) (le_self_add.trans ends.le))⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) := ⟨h.1,h.2.le.trans ends.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  have ab := le_self_add.trans q.land.near.le
  have at' := ab.trans bt
  have ao : a ≤ j.observeAt u r := ab.trans (q.land.drySide.le.trans (le_self_add.trans after))
  have placed (m) (hm : m < j.s.Q) := g.placed (m:=m) ⟨ready.trans date.1,date.2⟩ hm
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans last⟩
    ⟨⟨⟨fun m hm => by simp [(placed m hm).1,Kind.live],joined t date⟩,fun m hm => by
      rw [Twelve.index,(placed m hm).2,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]⟩,placed⟩ ?_
  intro k on out _
  have cap (z) (hz : z ∈ Set.Icc (j.observeAt u r) t) (m) (g' : flank (j:=j) r m) :
      (Seventeen.row j.A e.y z m).age.on + 4*j.s.Q < j.s.U :=
    q.near_age cover g' ⟨ao.trans hz.1,hz.2.trans (date.2.trans (last.trans q.room.le))⟩
      (hz.2.trans (date.2.trans last))
      (fun n g₁ z₁ d => g.outside n g₁ z₁ ⟨d.1,d.2.trans (hz.2.trans date.2)⟩)
  change (Seventeen.row j.A e.y t k).age.on + j.s.Q/2 + 1 < j.s.U
  by_cases ext : k < r.L ∨ r.R ≤ k
  · have := cap t ⟨date.1,le_rfl⟩ k ⟨on,ext⟩
    omega
  unfold outer at out
  have warm (m) (lp : lip (j:=j) r m) (tip : r.L = 0 ∨ r.R = j.s.Q) :
      42 < (Seventeen.row j.A e.y t m).age.on := by
    have st := clock tip m lp
    have move := (drift_short (N:=2)
      ((g.full m lp.1.1).during ready date.1 date.2)
      (fun z hz => by
        have : (Seventeen.row j.A e.y z m).age.on+4*j.s.Q < j.s.U := cap z hz m lp.1
        change (Seventeen.row j.A e.y z m).age.on < _
        omega) (by exact_mod_cast h.2.le)).1
    change (Seventeen.row j.A e.y (j.observeAt u r) m).age.on ≤
      (Seventeen.row j.A e.y t m).age.on+(2*2+2) at move
    omega
  rcases out with k₀|k₀
  · have lp : lip (j:=j) r r.R := ⟨⟨by omega,.inr le_rfl⟩,.inr rfl⟩
    have c := cap t ⟨date.1,le_rfl⟩ r.R lp.1
    have lo := warm r.R lp (by omega)
    have s := (layers_left (s:=r.R) lp.1.1 le_rfl (by omega) (by omega) (joined t date)).1
    rw [Nat.sub_self] at s
    subst k₀
    omega
  have lp : lip (j:=j) r (r.L-1) := ⟨⟨by omega,.inl (by omega)⟩,.inl (by omega)⟩
  have c := cap t ⟨date.1,le_rfl⟩ (r.L-1) lp.1
  have lo := warm (r.L-1) lp (by omega)
  have s := (layers_right (n:=r.L-1) (s:=k-(r.L-1)) (by omega) (by omega) (by omega) (joined t date)).1
  rw [show r.L-1+(k-(r.L-1)) = k by omega] at s
  omega

/-- The whole slot analysis: a held slot near an end is lit unless a single open pair stays, with
at least 22 pitches on each side. In particular an opening that reaches an end has no seam. -/
theorem NearHeld.lit_or_seam (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (clock : r.L = 0 ∨ r.R = j.s.Q →
      ∀ m, lip (j:=j) r m → 48 < (Seventeen.row j.A e.y (j.observeAt u r) m).age.on) :
    e.lit v ∨ ∃ k, 21 ≤ k ∧ k+23 ≤ j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
      (∀ t ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y t k) ∧
      ∀ t ∈ Set.Icc (purged j.A u+349*j.s.high) (j.warmEnd u r),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m :=
  (g.joined_or_seam q f cover len (le_self_add.trans later) last).imp_left
    (g.lit_of_joined q f cover later last clock)

/-- Every strike has an opening of at most 21 pitches with no struck pitch outside. It reaches an end only
if the end cell itself is struck. -/
theorem near_opening (active : ∃ k < j.s.Q, e.scar k) :
    ∃ r : Rims j.s, e.nearClear r ∧ 1 ≤ r.length ∧ r.length ≤ 21 ∧ e.scar r.L ∧ e.scar (r.R-1) := by
  let hits := (Finset.range j.s.Q).filter e.scar
  obtain ⟨n,on,hit⟩ := active
  have ne : hits.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,hit⟩⟩
  obtain ⟨onL,first⟩ := Finset.mem_filter.mp (hits.min'_mem ne)
  obtain ⟨onH,last⟩ := Finset.mem_filter.mp (hits.max'_mem ne)
  have lq := Finset.mem_range.mp onL
  have hq := Finset.mem_range.mp onH
  have gap : hits.min' ne ≤ hits.max' ne := Finset.min'_le _ _ (hits.max'_mem ne)
  have limit : hits.max' ne < hits.min' ne+21 := e.scar_span first last
  refine ⟨⟨hits.min' ne,hits.max' ne+1,by omega,by omega,by unfold delta; omega,
    fun _ _ => by unfold delta; omega⟩,?_,?_,?_,first,last⟩
  rotate_left
  · change 1 ≤ hits.max' ne+1-hits.min' ne
    omega
  · change hits.max' ne+1-hits.min' ne ≤ 21
    omega
  intro k valid out scar
  have w : k ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr valid,scar⟩
  have lo := Finset.min'_le _ _ w
  have hi := Finset.le_max' _ _ w
  change k < hits.min' ne ∨ hits.max' ne+1 ≤ k at out
  omega

/-- An opening of at most 21 pitches at an end has no seam: a held slot whose lip is once past tick 48
is lit. -/
theorem NearHeld.lit_at_tip (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) (tip : r.L = 0 ∨ r.R = j.s.Q)
    (clock : ∀ m, lip (j:=j) r m → 48 < (Seventeen.row j.A e.y (j.observeAt u r) m).age.on) :
    e.lit v := by
  refine (g.lit_or_seam q f cover len later last fun _ => clock).resolve_right ?_
  rintro ⟨k,_,_,_,_,_⟩
  unfold Rims.length at short
  omega
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.lit_or_seam
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.lit_at_tip
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.near_opening
