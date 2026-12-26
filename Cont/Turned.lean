module

public import Cont.Convert3

/-! **The record of a converting row on a real stage**, first part. Position i of the record is next to the root for i = 0: it is the
pitch i for the direction D = true and Q-1-i for D = false (`spot`). `tArm`, `tMem`, `tAge`, `tSib`: the old arm cell, the converted
member, the age and the sibling link of positions i and i+1, at date n.

`Row`: the named hypotheses. `order` is the rule `armCut`, at a clean read.

Here: the clauses `one`, `stays`, `cap`, `mono`, `wait` of the record, and the three links `arms`, `seam`, `meet`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section cells
variable {s : Level} {x y : Thirteen.Cell s} {D : Bool} {k : ℤ}

/-- The two colours of a cell. -/
def tone (c : Thirteen.Cell s) : Bool × Bool := (c.color,c.dominant)

/-- One colour, and one logical colour if both are arm cells. -/
def alike (x y : Thirteen.Cell s) : Prop :=
  x.color = y.color ∧ (Thirteen.along x.kind → Thirteen.along y.kind → x.dominant = y.dominant)

/-- y is a later state of x, which stayed live. -/
def held (x y : Thirteen.Cell s) : Prop :=
  y.color = x.color ∧ (Thirteen.along y.kind → Thirteen.along x.kind ∧ y.dominant = x.dominant)

theorem alike.of_tone (h : tone x = tone y) : alike x y := ⟨congrArg Prod.fst h,fun _ _ => congrArg Prod.snd h⟩

theorem alike.step {x' y' : Thirteen.Cell s} (h : alike x y) (a : held x x') (b : held y y') : alike x' y' :=
  ⟨a.1.trans (h.1.trans b.1.symm),fun m n => (a.2 m).2.trans ((h.2 (a.2 m).1 (b.2 n).1).trans (b.2 n).2.symm)⟩

theorem along_growth (D : Bool) : Thirteen.along (.growth D) := by cases D <;> simp [Thirteen.along]

/-- Two arm cells at neighbouring addresses, the nearer one at the same age or one ahead, are siblings. -/
theorem arm_link (gx : x.kind = .growth D) (gy : y.kind = .growth D) (ax : x.addr.val = k+sign D*s.Q)
    (ay : y.addr.val = k+sign D+sign D*s.Q) (k0 : 0 ≤ k) (kQ : k < s.Q) (l0 : 0 ≤ k+sign D) (lQ : k+sign D < s.Q)
    (lo : y.age.val ≤ x.age.val) (hi : x.age.val ≤ y.age.val+1) (color : x.color = y.color)
    (ink : x.dominant = y.dominant) : siblings x y D := by
  have lx : x.kind.live := by rw [gx]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have ly : y.kind.live := by rw [gy]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have ah : ahead x y := by
    have p := le_abs_self (y.addr.val-(s.Q:ℤ)/2)
    have n := neg_le_abs (y.addr.val-(s.Q:ℤ)/2)
    unfold Thirteen.ahead centerDist center
    refine abs_lt.mpr ?_
    cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at ax ay l0 lQ <;> constructor <;> omega
  refine ⟨lx,ly,.inl ⟨.inl ⟨ah,lo,hi⟩,by rw [ax,ay]; ring,⟨fun c => Kind.noConfusion (gx.symm.trans c),
    fun c => Kind.noConfusion (gy.symm.trans c)⟩,⟨fun c => Kind.noConfusion (gx.symm.trans c),fun _ _ => ⟨gx.trans gy.symm,ink⟩⟩,
    fun c => Kind.noConfusion (gy.symm.trans c),fun _ _ => ⟨gy.trans gx.symm,ink.symm⟩⟩,color,fun c => Kind.noConfusion (gx.symm.trans c)⟩

end cells

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {t u w : Time} {D : Bool}

/-- The pitch of position i: position 0 is next to the root of the arm. -/
def spot (j : Stage p d) (D : Bool) (i : ℕ) : ℤ := if D then (i:ℤ) else (j.s.Q:ℤ)-1-i

theorem spot_in (iQ : i < j.s.Q) : 0 ≤ spot j D i ∧ spot j D i < j.s.Q := by
  cases D <;> simp only [spot,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem spot_next (j : Stage p d) (D : Bool) (i : ℕ) : spot j D (i+1) = spot j D i+sign D := by
  cases D <;> simp only [spot,sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem spot_mate (j : Stage p d) (D : Bool) (i : ℕ) : mate (spot j D i) D = spot j D (i+1) := by
  cases D <;> simp only [spot,mate,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

/-- The cell of position i at date n. -/
def cellAt (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) : Thirteen.Cell j.s :=
  atCell j.A ⟨pt j z (spot j D i),date a n⟩

/-- Position i holds the old arm cell at date n. -/
def tArm (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) (i n : ℕ) : Prop :=
  i < j.s.Q ∧ n ≤ N ∧ armAt j z D (spot j D i) (date a n)

/-- Position i holds the converted member at date n. -/
def tMem (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) (i n : ℕ) : Prop :=
  i < j.s.Q ∧ n ≤ N ∧ claim j z (spot j D i) (date a n)

def tAge (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) : ℕ := (cellAt j z a D i n).age.val

/-- Positions i and i+1 are siblings at date n. -/
def tSib (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) : Prop :=
  siblings (cellAt j z a D i n) (cellAt j z a D (i+1) n) D

theorem claim.live (c : claim j z k t) : liveAt j z k t := by
  unfold liveAt
  rw [show (j.A.F (j.A.h (pt j z k) t)).kind = .member from c.1]
  exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

/-- The read of a call which writes at date n+1 saw the row of one of the last H dates. -/
theorem read_date {x : ℤ} (r : PhysicalRead j.A x u (date a (n+1))) (late : highN j.s ≤ n) :
    ∃ q, q ≤ n ∧ n < q+highN j.s ∧ ∀ y, j.A.h y u = j.A.h y (date a q) := by
  have sh : date a (n+1) < u+((highN j.s:ℕ):Time) := r.short
  have e1 : date a (n+1) = date a (n+1-highN j.s)+((highN j.s:ℕ):Time) := by
    rw [← date_add]
    congr 1
    omega
  rw [e1] at sh
  obtain ⟨q,l,_,b,st⟩ := grid_of (j := j) (lt_of_add_lt_add_right sh).le r.before.le
  have := date_lt.mp (b.trans_lt r.before)
  exact ⟨q,by omega,by omega,st⟩

/-- **The hypotheses on a converting row.** -/
structure Row (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop where
  watched : Watched j z a N
  /-- neighbouring live cells of the row have one color -/
  hue : ∀ i n, i+1 < j.s.Q → n ≤ N → liveAt j z (spot j D i) (date a n) → liveAt j z (spot j D (i+1)) (date a n) →
    alike (cellAt j z a D i n) (cellAt j z a D (i+1) n)
  /-- the candidate rule: an arm cell finishes only on a read which shows its outer neighbour, if that is an arm cell of the
  row, at the last age -/
  order : ∀ i n, i+1 < j.s.Q → n+1 ≤ N → ∀ u, PhysicalRead j.A (pt j z (spot j D i)) u (date a (n+1)) →
    guard j.A.M j.A.h (pt j z (spot j D i)) u true → armAt j z D (spot j D i) u → claim j z (spot j D i) (date a (n+1)) → armAt j z D (spot j D (i+1)) u →
    (atCell j.A ⟨pt j z (spot j D i),u⟩).color = (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).color →
    (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).age.val+1 = j.s.U

namespace Row
variable (R : Row j z a N D)
include R

omit R in
theorem one (x : tArm j z a N D i n) : ¬tMem j z a N D i n := fun y => x.2.2.not_claim y.2.2

theorem stays (nN : n+1 ≤ N) (x : tMem j z a N D i n) : ¬tArm j z a N D i (n+1) := fun y => by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  exact y.2.2.not_claim (R.watched.claim_on (Nat.le_succ n) nN k0 kQ x.2.2 fun q l h => by
    obtain rfl : q = n+1 := by omega
    exact y.2.2.live)

omit R in
theorem cap (i n : ℕ) : tAge j z a D i n+1 ≤ j.s.U := (cellAt j z a D i n).age.isLt

theorem mono (nN : n+1 ≤ N) (x : tArm j z a N D i n) (y : tArm j z a N D i (n+1)) : tAge j z a D i n ≤ tAge j z a D i (n+1) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  exact (R.watched.mixed_step nN k0 kQ (.inl x.2.2) y.2.2.live).2.2 x.2.2 y.2.2

/-- **Finish of an arm cell, with the order.** -/
theorem wait (late : highN j.s ≤ n) (nN : n+1 ≤ N) (x : tArm j z a N D i n) (y : tMem j z a N D i (n+1)) :
    tAge j z a D i n+1 = j.s.U ∧ tAge j z a D i (n+1) = 0 ∧ ∃ q, q ≤ n ∧ n < q+highN j.s ∧
      (i+1 < j.s.Q → tArm j z a N D (i+1) q → tAge j z a D (i+1) q+1 = j.s.U) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  have ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) ≠ j.A.h (pt j z (spot j D i)) (date a n) :=
    fun e => x.2.2.not_claim ((claim_congr e).mp y.2.2)
  have lv := y.2.2.live
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ nN ch lv
  have xu : armAt j z D (spot j D i) u := (armAt_congr same).mpr x.2.2
  obtain ⟨au,e⟩ := (mixed_call r k0 kQ (.inl xu) lv).2.1 xu y.2.2
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .growth D := xu.1
  obtain ⟨_,_,age0,_⟩ := f.converts g e lv
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have a1 : tAge j z a D i n = (atCell j.A ⟨pt j z (spot j D i),u⟩).age.val := by
    unfold tAge cellAt atCell
    rw [same]
  have lim : (atCell j.A ⟨pt j z (spot j D i),u⟩).age.val < j.s.U := (atCell j.A ⟨pt j z (spot j D i),u⟩).age.isLt
  have au' : (atCell j.A ⟨pt j z (spot j D i),u⟩).age.val = j.s.U-1 := au
  refine ⟨by omega,age0,q,qn,nq,fun iq yu => ?_⟩
  have clean := (R.watched _ k0 kQ u ((date_le.mpr (Nat.zero_le _)).trans (r.short.le.trans (by
    gcongr
    exact le_mul_of_one_le_left zero_le (by norm_num)))) (r.before.le.trans (date_le.mpr nN))).2
  have yu' : armAt j z D (spot j D (i+1)) u := (armAt_congr (st _)).mpr yu.2.2
  have tone : (atCell j.A ⟨pt j z (spot j D i),u⟩).color = (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).color := by
    have xq : liveAt j z (spot j D i) (date a q) := by
      have h := xu.live
      unfold liveAt at h ⊢
      rwa [st] at h
    have h := (R.hue i q iq yu.2.1 xq yu.2.2.live).1
    unfold cellAt atCell at h
    unfold atCell
    rw [st,st]
    exact h
  have := R.order i n iq nN u r clean xu y.2.2 yu' tone
  have a2 : tAge j z a D (i+1) q = (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).age.val := by
    unfold tAge cellAt atCell
    rw [st]
  omega

/-- Two arm cells with layered ages are siblings. -/
theorem arms (iQ : i+1 < j.s.Q) (x : tArm j z a N D i n) (y : tArm j z a N D (i+1) n)
    (lo : tAge j z a D (i+1) n ≤ tAge j z a D i n) (hi : tAge j z a D i n ≤ tAge j z a D (i+1) n+1) : tSib j z a D i n := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  rw [spot_next] at l0 lQ
  exact arm_link x.2.2.1 y.2.2.1 x.2.2.2.1 (y.2.2.2.1.trans (by rw [spot_next])) k0 kQ l0 lQ lo hi
    (R.hue i n iQ x.2.1 x.2.2.live y.2.2.live).1
    ((R.hue i n iQ x.2.1 x.2.2.live y.2.2.live).2 (x.2.2.1 ▸ along_growth D) (y.2.2.1 ▸ along_growth D))

/-- A member at age 0 and the arm cell outside it at the last age are siblings. -/
theorem seam (iQ : i+1 < j.s.Q) (x : tMem j z a N D i n) (y : tArm j z a N D (i+1) n)
    (young : tAge j z a D i n = 0) (old : tAge j z a D (i+1) n+1 = j.s.U) : tSib j z a D i n := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  rw [spot_next] at l0 lQ
  have S : Seam (cellAt j z a D i n) (cellAt j z a D (i+1) n) D D (spot j D i) :=
    ⟨x.2.2.1,y.2.2.1,x.2.2.2,y.2.2.2.1.trans (by rw [spot_next]),k0,kQ,l0,lQ⟩
  exact S.link young (by unfold tAge at old; omega) (R.hue i n iQ x.2.1 x.2.2.live y.2.2.live).1

end Row
end
end Gacs.Paper.SteadyBirth
