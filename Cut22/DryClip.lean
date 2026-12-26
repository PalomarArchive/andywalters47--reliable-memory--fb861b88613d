module

public import Cut22.CoreClip
public import Gacs.Paper.S17.GermCut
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

/-! Local form of CLAUDE_2 Window, Sides, Donor and Dry. A terminal
wall on only one side is sufficient. The actual Q and center are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

/-- The lower and upper dwell as numbers, and a quarter of the lower one rounded up. -/
def lowN (s : Level) : ℕ := Eleven.lower s.plan.R s.n
def highN (s : Level) : ℕ := Eleven.upper s.plan.R s.n
def lagN (s : Level) : ℕ := (lowN s+3)/4

theorem low_cast (s : Level) : ((lowN s : ℕ) : Time) = s.low := rfl
theorem high_cast (s : Level) : ((highN s : ℕ) : Time) = s.high := rfl

theorem low_pos (s : Level) : 0 < lowN s := by
  have := (limits s).2.2.1
  rw [←low_cast] at this
  exact_mod_cast this

theorem low_high (s : Level) : lowN s ≤ highN s := by
  have := (limits s).2.2.2.1
  rw [←low_cast,←high_cast] at this
  exact_mod_cast this

theorem ratio (s : Level) : 402*highN s ≤ 403*lowN s := s.plan.lock_cost s.n

theorem lag_pos (s : Level) : 0 < lagN s := by have := low_pos s; unfold lagN; omega
theorem lag_high (s : Level) : lagN s ≤ highN s := by have := low_pos s; have := low_high s; unfold lagN; omega
theorem lag_slack (s : Level) : highN s ≤ lowN s+lagN s := by have := ratio s; unfold lagN; omega

/-- The pitch with number k over the base z. -/
def pt (j : Stage p d) (z k : ℤ) : ℤ := z+k*(j.s.B:ℤ)

theorem near_right (j : Stage p d) (z k : ℤ) : Gap15.near j.A (pt j z k) true = pt j z (k+1) := by
  simp only [Gap15.near,Ten.shift,ite_true,pt,show j.A.M.B = j.s.B from rfl]
  ring

theorem near_left (j : Stage p d) (z k : ℤ) : Gap15.near j.A (pt j z k) false = pt j z (k-1) := by
  simp only [Gap15.near,Ten.shift,Bool.false_eq_true,ite_false,pt,show j.A.M.B = j.s.B from rfl]
  ring

/-- A member at pitch k of the base z with exactly this address. -/
def claim (j : Stage p d) (z k : ℤ) (t : Time) : Prop :=
  member j.A (pt j z k) t ∧ (j.markAt (pt j z k) t).addr.val = k

/-- Date number n of a window which starts at a. -/
def date (a n : ℕ) : Time := ((a+n:ℕ):Time)

theorem date_le {a m n : ℕ} : date a m ≤ date a n ↔ m ≤ n := by unfold date; rw [Nat.cast_le]; omega
theorem date_lt {a m n : ℕ} : date a m < date a n ↔ m < n := by unfold date; rw [Nat.cast_lt]; omega
theorem date_add (a m n : ℕ) : date a (m+n) = date a m+(n:Time) := by unfold date; push_cast; ring

/-- At this read the central member of the base z is retired by Finish. -/
def retires (j : Stage p d) (z : ℤ) (u : Time) : Prop :=
  claim j z (center j.s) u ∧ Control.ending (j.readControl (pt j z (center j.s)) u) ∧
    (j.A.F (j.A.h (pt j z (center j.s)) u)).doomed = true

/-- The conditions of the window. The last three are the ones a dry stretch away from the age cut must supply. -/
structure Window (j : Stage p d) (z : ℤ) (a N : ℕ) (anchor : ℤ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, |k-anchor| ≤ 310 → -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true
  /-- No other kind turns into a member of this base. -/
  graft : ∀ k : ℤ, |k-anchor| ≤ 308 → 0 ≤ k → k < j.s.Q → ∀ u w : Time, date a 0 ≤ w → w ≤ date a N → PhysicalRead j.A (pt j z k) u w →
    ¬member j.A (pt j z k) u → claim j z k w → (j.A.F (j.A.h (pt j z k) u)).kind = .latent
  /-- No member of this base meets a partner of another kind on an inner side. -/
  pure : ∀ (k : ℤ) (dir : Bool) (t : Time), |k-anchor| ≤ 308 → date a 0 ≤ t → t ≤ date a N → claim j z k t →
    ¬endCell dir (j.A.F (j.A.h (pt j z k) t)).toHead → j.contact (pt j z k) dir t →
    member j.A (Gap15.near j.A (pt j z k) dir) t
  /-- No read of the window really retires the central member of this base, the only exit site of the strip. -/
  early : ∀ u w : Time, date a 0 ≤ w → w ≤ date a N → u < w → w ≤ u+j.s.high →
    Gap15.producedAt j.A (pt j z (center j.s)) u w → ¬retires j z u
  /-- The strip stands around the center, so it contains no other exit site. -/
  core : anchor ≤ center j.s+86 ∧ center j.s ≤ anchor+86

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- Two claims at neighboring pitches in contact. -/
def touch (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) : Prop :=
  claim j z k (date a n) ∧ claim j z (k+1) (date a n) ∧ j.contact (pt j z k) true (date a n)

def load (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) : ℕ := loadAt j.fields ⟨pt j z k,date a n⟩

/-- The edge on a side of k. -/
def edge (k : ℤ) (dir : Bool) : ℤ := if dir then k else k-1
/-- The partner on a side of k. -/
def mate (k : ℤ) (dir : Bool) : ℤ := if dir then k+1 else k-1
/-- The side is inside the row. -/
def inner (j : Stage p d) (k : ℤ) (dir : Bool) : Prop := if dir then k < j.s.Q-1 else 0 < k

theorem near_mate (j : Stage p d) (z k : ℤ) (dir : Bool) : Gap15.near j.A (pt j z k) dir = pt j z (mate k dir) := by
  cases dir
  · exact near_left j z k
  · exact near_right j z k

theorem end_iff (c : claim j z k t) (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    endCell dir (j.A.F (j.A.h (pt j z k) t)).toHead ↔ ¬Contested.inner j k dir := by
  have e : index (j.A.F (j.A.h (pt j z k) t)).toHead = k := by
    change (j.markAt (pt j z k) t).addr.val%(j.s.Q:ℤ) = k
    rw [c.2]
    exact Int.emod_eq_of_lt k0 kQ
  unfold endCell
  rw [e]
  change k = endAddr j.s dir ↔ _
  cases dir <;> simp only [endAddr,Contested.inner,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem claim_range (c : claim j z k t) : 0 ≤ k ∧ k < j.s.Q := by
  have := (j.registered c.1).2
  rw [show (j.markAt (pt j z k) t).toCell.addr.val = k from c.2] at this
  exact this

/-- A live cell which is not a member. -/
def arm (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  (j.A.F (j.A.h x t)).kind.live ∧ (j.A.F (j.A.h x t)).kind ≠ .member

/-- The raw address. -/
def rawAt (j : Stage p d) (x : ℤ) (t : Time) : ℤ := (atCell j.A ⟨x,t⟩).addr.val

/-- An arm which Finish would turn into the claim k of the base z. -/
def aimed (j : Stage p d) (z k : ℤ) (t : Time) : Prop := arm j (pt j z k) t ∧ rawAt j (pt j z k) t%(j.s.Q:ℤ) = k

/-- No arm which is aimed at the claim k of the base z stands at the last age at time t. -/
def cold (j : Stage p d) (z k : ℤ) (t : Time) : Prop :=
  aimed j z k t → (j.A.F (j.A.h (pt j z k) t)).age.val < j.s.U-1

/-- An aimed cell which is not at the last age does not become a claim. -/
theorem no_finish {u w : Time} (r : PhysicalRead j.A (pt j z k) u w) (c : cold j z k u) (old : ¬member j.A (pt j z k) u)
    (new : claim j z k w) : (j.A.F (j.A.h (pt j z k) u)).kind = .latent := by
  have f := j.physical (atTime j.A.h u) (pt j z k) _ r.called
  by_cases live : (j.A.F (j.A.h (pt j z k) u)).kind.live
  · exfalso
    have nl : (j.A.F (j.A.h (pt j z k) w)).kind.live := by
      rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1]; trivial
    rcases (f.survivor live nl).2 with ⟨no,eq⟩|⟨e,_,eq⟩
    · have head := congrArg Head.kind (f.head nl.1)
      rw [eq] at head
      exact old (head.symm.trans new.1)
    · refine (c ⟨⟨live,old⟩,?_⟩).ne e.1
      have head := congrArg (fun q : Head _ => (q.addr:ℤ)) (f.head nl.1)
      rw [eq] at head
      exact head.symm.trans new.2
  · by_contra other
    have vac : (j.A.F (j.A.h (pt j z k) u)).kind = .vac := by
      by_contra q
      exact live ⟨q,other⟩
    have := (f.canonical vac (by
      change (j.A.F (j.A.h (pt j z k) w)).kind ≠ .vac
      rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1]; decide)).1
    have this : (j.A.F (j.A.h (pt j z k) w)).kind = .latent := this
    rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1] at this
    exact Kind.noConfusion this

/-- The physical conditions of a window. -/
structure DryRow (j : Stage p d) (z : ℤ) (a N : ℕ) (anchor : ℤ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, |k-anchor| ≤ 310 → -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true
  cold : ∀ k : ℤ, |k-anchor| ≤ 309 → 0 ≤ k → k < j.s.Q → ∀ v : Time, date a 0 ≤ v+j.s.high → v ≤ date a N → cold j z k v
  kept : ∀ u w : Time, date a 0 ≤ w → w ≤ date a N → u < w → w ≤ u+j.s.high →
    Gap15.producedAt j.A (pt j z (center j.s)) u w → ¬retires j z u
  /-- The strip stands around the center, so it contains no other exit site. -/
  core : anchor ≤ center j.s+86 ∧ center j.s ≤ anchor+86

set_option maxHeartbeats 1500000 in
theorem DryRow.window {anchor : ℤ} (D : DryRow j z a N anchor) : Window j z a N anchor where
  fund := D.fund
  warm := D.warm
  tests := D.tests
  graft k loc k0 kQ u w l h r old new := no_finish r (D.cold k (by omega) k0 kQ u (l.trans r.short.le) (r.before.le.trans h)) old new
  pure k dir t loc l h c inner hit := by
    by_contra other
    have r := claim_range c
    have side : Contested.inner j k dir := by_contra fun q => inner ((end_iff c r.1 r.2).mpr q)
    have low : 0 ≤ mate k dir ∧ mate k dir < j.s.Q := by
      cases dir
      · change 0 < k at side
        simp only [mate,Bool.false_eq_true,ite_false]; omega
      · change k < j.s.Q-1 at side
        simp only [mate,ite_true]; omega
    have hit' : siblings (atCell j.A ⟨pt j z k,t⟩) (atCell j.A ⟨pt j z (mate k dir),t⟩) dir := by
      rw [←near_mate]; exact hit
    rw [near_mate] at other
    have next : mate k dir = k+Twelve.sign dir := by
      cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true]; ring
    have own : ((atCell j.A ⟨pt j z k,t⟩).addr.val:ℤ) = k := c.2
    have aim : rawAt j (pt j z (mate k dir)) t%(j.s.Q:ℤ) = mate k dir := by
      rcases hit'.2.2.1 with s|s
      · have : rawAt j (pt j z (mate k dir)) t = _ := s.2.1
        rw [this,own,←next,Int.emod_eq_of_lt low.1 low.2]
      · have : rawAt j (pt j z (mate k dir)) t%(j.s.Q:ℤ) = ((atCell j.A ⟨pt j z k,t⟩).addr.val:ℤ)%(j.s.Q:ℤ)+_ := s.address
        rw [this,own,Int.emod_eq_of_lt r.1 r.2,←next]
    exact Seventeen.missed (Control.legal_actor (j.cell (j.A.h (pt j z k) t)))
      (Control.legal_actor (j.cell (j.A.h (pt j z (mate k dir)) t))) c.1 other
      (D.cold (mate k dir) (by rw [abs_le] at loc ⊢; cases dir <;> simp only [mate,Bool.false_eq_true,ite_false,ite_true] <;> omega) low.1 low.2 t (l.trans le_self_add) h ⟨⟨hit'.2.1,other⟩,aim⟩) inner hit'
  early := D.kept
  core := D.core

open Gacs.Paper.Frontier.Stage.RecoveryWindow
/-- Every input on the interval actually chosen in clip_to_tip. -/
theorem ready_window (f : funded j.s) {w b : Time} {n : ℕ} (wall : BandSupply j z n w b)
    (on : n < j.s.Q) (core : (n:ℤ) ≤ center j.s+86 ∧ center j.s ≤ (n:ℤ)+86) {A : ℕ}
    (early : w+1000000*j.s.high ≤ (A:Time)) (last : (A:Time)+375000000000*j.s.high+3*j.s.high ≤ b)
    (kept : NoRetire j (z+center j.s*j.s.B) (A:Time) ((A:Time)+375000000000*j.s.high)) :
    Window j z A (375000000000*highN j.s) n ∧
      ∀ m ≤ 375000000000*highN j.s, ¬claim j z n (date A m) := by
  let N := 375000000000*highN j.s
  have eq : date A N = (A:Time)+375000000000*j.s.high := by unfold date N; push_cast; rfl
  have base : date A 0 = (A:Time) := by simp [date]
  have q : date A N+3*j.s.high ≤ b := eq.symm ▸ last
  have loc (k : ℤ) (h : |k-n| ≤ 310) :
      |pt j z k-Nineteen.place j.s z n| ≤ 312*(j.s.B:ℤ) := by
    rw [show pt j z k-Nineteen.place j.s z n = (k-n)*(j.s.B:ℤ) by unfold pt Nineteen.place; ring]
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  constructor
  · refine DryRow.window ⟨f,?_,?_,?_,?_,core⟩
    · have cost := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (6:Time) ≤ 1000000) (zero_le (a:=j.s.high))) w).trans early
      have six : 6*((highN j.s:ℕ):Time) ≤ A := le_add_self.trans cost
      exact_mod_cast six
    · intro k small _ _ v h l
      rw [base] at h
      refine wall.tests _ (loc k small) v ?_ ((add_le_add_left l _).trans q)
      refine le_of_add_le_add_right (le_trans ?_ (early.trans h))
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    · intro k small _ _ v h l aim
      rw [base] at h
      have ready : w+200000*j.s.high ≤ v := by
        refine le_of_add_le_add_right (le_trans ?_ (early.trans h))
        rw [add_assoc,show 200000*j.s.high+j.s.high = 200001*j.s.high by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      have own : Twelve.colony (pt j z k) (atCell j.A ⟨pt j z k,v⟩).toHead = z := by
        unfold Twelve.colony
        have idx : index (atCell j.A ⟨pt j z k,v⟩).toHead = k := aim.2
        rw [idx]; unfold pt; ring
      refine lt_of_not_ge fun high => wall.cold _ (loc k (by omega)) _ ready
        ((add_le_add_left l _).trans q) own ⟨aim.1.1,aim.1.2,high.trans le_self_add⟩
    intro u v t h l r call hit
    exact kept u v (base.ge.trans t) (h.trans eq.le) l r call ⟨hit.1.1,hit.2⟩
  intro m bound hit
  have now : w ≤ date A m :=
    le_self_add.trans (early.trans (base.ge.trans (date_le.mpr (Nat.zero_le _))))
  have dry := ((date_le (a:=A)).mpr bound).trans (le_self_add.trans q)
  apply wall.blank _ now dry
  have act : j.present (pt j z n) (date A m) := (j.ground.letters _ (by
    change (j.A.F (j.A.h (pt j z n) (date A m))).kind.live
    rw [show (j.A.F (j.A.h (pt j z n) (date A m))).kind = .member from hit.1]; trivial)).1
  refine ⟨act,?_⟩
  change (j.markAt (pt j z n) (date A m)).addr.val%(j.s.Q:ℤ) = (n:ℤ)
  rw [hit.2]
  exact Int.emod_eq_of_lt (by omega) (by omega)
end
end Gacs.Paper.Contested

