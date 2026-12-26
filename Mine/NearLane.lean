module

public import Mine.NearShoal
public import Mine.NearQuiet
public import Mine.TracesLate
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

/-! `NearHeldSlots` for every strike whose opening keeps three pitches clear of both ends. One slot-long window
without loss or arrival is enough. The two theorems of `TracesStill` that ask for 45 pitches are repeated for 3. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m n k : ℕ} {a b t u v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {i m n k : ℕ} {a b u t v : Time}

/-- No loss and no arrival in the band from u to t: the set of members is constant. -/
theorem Urgent.near_fixed (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Shoal r) (later : v+45490*j.s.high ≤ u)
    (ord : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) t)
    (still : ¬e.arrival r (purged j.A u) t) :
    Support.Fixed j e.y r (purged j.A u) t := by
  have date : v ≤ u := le_self_add.trans later
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (date.trans le_self_add)))
  have ext (k) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    (seen k ⟨on,out⟩ _ ⟨lo,ord⟩).1
  refine ⟨ord,span_rows q.hit q.room date last,
    q.pen_held f lane.pos lane.top lane.clear date last seen ?_,ext,?_,?_⟩
  · intro n ln nr c uc _ live h ch ht
    exact stays_member (none n ln nr) uc ch ht live
  · intro k on z period here
    by_cases out : k < r.L ∨ r.R ≤ k
    · exact ext _ on out
    rcases period.1.eq_or_lt with eq|earlier
    · rwa [eq]
    exact Classical.byContradiction fun missing => still
      ⟨k,by omega,by omega,missing,z,⟨earlier,period.2⟩,here⟩
  intro k _ kr z d₀ d₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside) ⟨begin₀.trans d₀,d₁.trans last⟩ other live)

/-- One still window makes its slot calm. No bid needs to be watched. -/
theorem Still.near_calm (z : e.Still r a v n) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (lane : e.Shoal r) (one : 1 ≤ n)
    (room : n < 1100) : e.Calm r a (slot j v n) := by
  have l : 0 < r.L := lane.pos
  have h : r.R < j.s.Q := lane.top
  have seen := z.outside
  have none := z.held
  have still := z.same
  rw [←gate_open] at seen still
  rw [←gate_open,←gate_open] at none
  rw [←gate_open] at still
  have ord : purged j.A (gate j v n) ≤ purged j.A (gate j v (n+1)) :=
    add_le_add_left (gate_mono j v (Nat.le_succ _)) _
  have later : v+45490*j.s.high ≤ gate j v n := by
    refine le_trans ?_ (gate_mono j v one)
    unfold gate
    rw [Nat.cast_one,one_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last : purged j.A (gate j v (n+1)) ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (gate_mono j v (show n+1 ≤ 1100 by omega)) _).trans ?_
    change gate j v 1100+5700*j.s.high ≤ _
    unfold gate
    rw [show v+43490*j.s.high+((1100:ℕ):Time)*(54475*j.s.high)+5700*j.s.high =
      v+59971690*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have fixed := q.near_fixed f init big lane later ord last seen none still
  have start : purged j.A (gate j v n)+2000*j.s.high = purged j.A (slot j v n) := by
    change gate j v n+5700*j.s.high+2000*j.s.high = slot j v n+5700*j.s.high
    rw [←gate_slot]
    ring
  have low : purged j.A (gate j v n) ≤ purged j.A (slot j v n) := start ▸ le_self_add
  have high : j.warmEnd (slot j v n) r+3700*j.s.high ≤ purged j.A (gate j v (n+1)) := by
    rw [gate_open]
    exact add_le_add_left (slot_closed l h n) _
  have top : j.warmEnd (slot j v n) r ≤ purged j.A (gate j v (n+1)) := le_self_add.trans high
  refine ⟨fun k o z y => seen k o z ⟨y.1,y.2.trans top⟩,
    fun k lk kr bad => none k lk kr (fell_mono low top bad),?_,?_⟩
  · rintro ⟨k,lk,kr,missing,z,date,live⟩
    have on : k < j.s.Q := by omega
    have dz : z ∈ Set.Icc (purged j.A (gate j v n)) (purged j.A (gate j v (n+1))) :=
      ⟨low.trans date.1.le,date.2.trans top⟩
    exact missing ((fixed.run on dz live).live _ ⟨low,date.1.le.trans dz.2⟩)
  refine fixed.no_bid f (by have := q.core.size; omega) l h ?_ ?_ ?_ ?_ ?_
  · intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.long_young lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (hw.2.trans last) (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.exterior_calm lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · intro k rk on w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.near_joint f lane.cover.near_clear on (.inr rk) ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · rw [←start]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans high


/-- An opening off the ends that holds every struck pitch and does not lie wholly within the last 22. -/
theorem shoal_of (cover : e.nearClear r) (l : 3 ≤ r.L) (h : r.R+3 ≤ j.s.Q) (lo : 22 ≤ r.R)
    (hi : r.L+22 ≤ j.s.Q) (size : 100 ≤ j.s.Q) : e.Shoal r := by
  refine ⟨l,h,fun k on out => ⟨on,cover k on out,?_⟩⟩
  have c : center j.s = (j.s.Q:ℤ)/2 := rfl
  rcases lt_trichotomy (k:ℤ) (center j.s) with low|mid|high
  · rcases out with left|right
    · exact .inl ⟨on,fun _ l w => cover l (by omega) (.inl (by omega)),fun w => by omega⟩
    · refine .inr ⟨?_,?_⟩ <;> unfold delta <;> omega
  · refine .inr ⟨?_,?_⟩ <;> unfold delta <;> omega
  rcases out with left|right
  · refine .inr ⟨?_,?_⟩ <;> unfold delta <;> omega
  exact .inl ⟨on,fun w => by omega,fun _ l w z => cover l w (.inr (by omega))⟩
end RecoveryWindow
end Stage

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- Every struck pitch has 22 others between it and each end. -/
def offEnds {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow) : Prop :=
  ∀ k < j.s.Q, e.scar k → 22 ≤ k ∧ k+22 < j.s.Q

/-- Input 3a for strikes 22 pitches off the ends: one slot-long window in which the row keeps its members. -/
def NearStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      offEnds e → ∃ r', e.Shoal r' ∧ ∃ n, 1 ≤ n ∧ n < 1000 ∧ e.Still r' a v n

/-- The same from local blame in the first 26 slots, the near-end form of `LateL`. -/
def NearLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      offEnds e → ∃ r', e.Shoal r' ∧ e.planted r' a (j.warmEnd (slot j v 25) r') ∧ ∃ G, e.LateBlame r' v G

/-- Input 3a for strikes that touch the last 22 pitches: `NearHeldSlots` as it stands. -/
def NearEdgeSlots : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e →
      ∃ r' : Rims j.s, e.nearClear r' ∧ 1 ≤ r'.length ∧ ∃ n < 1000, e.NearHeld r' a (slot j v n) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q → ∀ m, lip (j:=j) r' m →
          48 < (Seventeen.row j.A e.y (j.observeAt (slot j v n) r') m).age.on)

theorem near_still_of_late (h : NearLate) : NearStill := by
  intro g j init e req i v a b r rem tip dark off
  obtain ⟨r',shape,out,G,blame⟩ := h g j init e req rem tip dark off
  obtain ⟨c,hc,still⟩ := still_of_stretch (m:=3) shape.pos shape.top out blame.quiet
  exact ⟨r',shape,3+c,by omega,by omega,still⟩

theorem near_held_of (one : NearStill) (two : NearEdgeSlots) : NearHeldSlots := by
  intro g j init e req i v a b r rem tip dark
  by_cases off : offEnds e
  swap
  · exact two g j init e req rem tip dark off
  obtain ⟨r',shape,n,first,idx,still⟩ := one g j init e req rem tip dark off
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have calm := still.near_calm q paid init large shape first (by omega)
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  refine ⟨r',shape.clear,len,n,idx,near_calm_held q paid init large shape idx calm,fun bad => ?_⟩
  have l := shape.pos
  have h := shape.top
  omega

/-- relight's exact statement, with the near-end input in its present parts. -/
theorem actual_of_near_parts (one : LateL) (two : LongClocks) (a : NearLate) (b : NearEdgeSlots)
    (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_late one two
    (near_tip_of_clocks (near_held_of (near_still_of_late a) b) (near_clocks_of_gaps c) d) four
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.near_held_of
#print axioms Gacs.Paper.Frontier.GTargets.near_still_of_late
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_near_parts
