module

public import Ports.Lone
public import Wait.Mask

/-! CLAUDE_1, 24 December 2026. §§20.1–20.3. One mask from the damage alone. It serves every window of a colony and
of both its neighbours at once, also for strikes near, not only on, a column, so also for the period before a sample.
Its dates are counted from the strike, not from a guard: the strike is isolated for five upper dwells to both sides, so
the guard may be moved. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Cradle.Glass.Thrust (Between Away)
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o : ℤ} {a v₀ : Time} {scar : Fin 2 → ℕ} {i k l : ℕ}

/-- The mask leaves only columns this far from all damage, as many as the proof for a newborn asks for. -/
def shoulder : ℕ := 1000000000000000

theorem shoulder_symbol {s : Level} {r : ℕ} (scale : Live.Parity.Height.Scale s.plan r) (room : Lift21.wideEnough ≤ s.plan.R) :
    2*shoulder+3000 ≤ 54*s.P := by
  have huge := (by decide : 210 * (1000000000000000:ℕ)^5 < Lift21.wideEnough).trans_le room
  rw [scale.rate] at huge
  have base : 1000000000000000 < s.plan.a := by
    by_contra! h
    exact huge.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have : s.plan.a ≤ s.P := (Eleven.divides_colony s.plan s.n).1
  have rad : shoulder = 1000000000000000 := rfl
  rw [rad]
  clear huge scale room
  calc 2*1000000000000000+3000 ≤ 54*1000000000000000 := by norm_num
    _ ≤ 54*s.P := Nat.mul_le_mul_left _ (base.le.trans this)

/-- A date within the isolation of the strike at `v`. -/
def around (j : Stage (Assembly.receiver.design g) g.val) (v c : Time) : Prop :=
  v < c+5*j.s.next.high ∧ c < v+5*j.s.next.high

/-- No damage near the date `v` comes near the column `i` of the colony at `o`. -/
def Free (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ) (v : Time) (o : ℤ) (i : ℕ) : Prop :=
  ∀ X c, X ∈ Ten.I j.s.next.B x true → around j v c → j.h X c ∈ j.L.L.bad →
    ((shoulder:ℤ)+460)*(j.s.B:ℤ) < |X-Nineteen.place j.s o i|

/-- The mask of the colony at `o`. -/
def Broad (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ) (v : Time) (scar : Fin 2 → ℕ) (o : ℤ) : Prop :=
  scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s+8 → ∀ bit, bit < 54*j.s.P → Free j x v o (54*j.s.P*p+bit)

/-- The dates of a guard at `b` lie within the isolation. -/
theorem around_of {b v c : Time} (lo : v ≤ b+3*j.s.next.high) (hi : b+3*j.s.next.high < v+5*j.s.next.high)
    (act : Ten.active j.s.next.high b c) : around j v c := by
  obtain ⟨l,r⟩ := act
  refine ⟨?_,r.trans_lt hi⟩
  rify at lo l ⊢; linarith only [lo,l]

/-- **The guard may be moved** over the isolation of the strike. -/
theorem moved_guard {b v : Time} {y : ℤ} (wide : Twenty.guarded j.r j.h x a true) (hit : hitAt j.s j.L j.h x a false y v)
    (lo : v < b+3*j.s.next.high) (hi : b+3*j.s.next.high < v+5*j.s.next.high) : Twenty.guarded j.r j.h x b true := by
  rintro t act ⟨z,inz,bad⟩
  have near := around_of lo.le hi act
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have iy := Ten.in_I.mp hit.1
  change z ∈ Ten.I j.s.next.B x true at inz
  have iz := Ten.in_I.mp inz
  simp only [Bool.false_eq_true,ite_false] at iy
  simp only [ite_true] at iz
  let U := Eleven.size j.s.plan.large (j.s.n+1)
  let V := Eleven.size j.s.plan.large j.s.n
  let D := Ten.damage j.L.L.bad j.h
  have big : marked j.s j.L j.h z t := (marked_iff j.r j.h z t).mp bad
  have iy' : y ∈ Ten.I j.s.next.B x true := Ten.in_I.mpr (by simp only [ite_true]; omega)
  have m : ¬marked j.s j.L j.h y v := fun k =>
    wide v hit.2.1 ⟨y,iy',(marked_iff j.r j.h y v).mpr k⟩
  have here : Ten.point y v ∈ D := (Ten.damage_iff ..).mpr hit.2.2
  have touched : Ten.link U (Ten.point y v) (Ten.point z t) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y z ∧ Ten.within (5*(j.s.next.high:ℝ)) (-(v:ℝ)) (-(t:ℝ))
    refine ⟨by unfold Restore.near Ten.grip; omega,?_⟩
    obtain ⟨l,r⟩ := near
    rify at l r
    constructor <;> linarith only [l,r]
  exact Ten.linkedDeletion _ _ _ _ _ here m touched big

theorem unfree {v : Time} (h : ¬Free j x v o i) :
    ∃ X c, X ∈ Ten.I j.s.next.B x true ∧ around j v c ∧ j.h X c ∈ j.L.L.bad ∧
      |X-Nineteen.place j.s o i| ≤ ((shoulder:ℤ)+460)*(j.s.B:ℤ) := by
  unfold Free at h
  push Not at h
  exact h

theorem deepQ (j : Stage (Assembly.receiver.design g) g.val) : 10000000000000000 ≤ j.s.Q := by
  let A := Ribbon.receiver305 g
  have sz : 2*shoulder+3000 ≤ 54*j.s.P := shoulder_symbol A.scale A.margins.smallGap
  have usd : 11*((checks j.s + 8)*(54*j.s.P)) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have two := Nat.mul_le_mul_right (54*j.s.P) (show 8 ≤ checks j.s+8 by omega)
  have sho : shoulder = 1000000000000000 := rfl
  omega

theorem body_room (j : Stage (Assembly.receiver.design g) g.val) : (0:ℤ) < j.s.B ∧
    (10000000000000000:ℤ)*j.s.B ≤ j.s.next.B ∧ ∀ {n : ℕ}, 5*n ≤ j.s.Q → 0 ≤ (n:ℤ)*j.s.B ∧ 5*((n:ℤ)*j.s.B) ≤ j.s.next.B := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have eq : (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B := by exact_mod_cast (limits j.s).1
  refine ⟨pos,?_,fun {n} h => ⟨mul_nonneg (Int.natCast_nonneg _) pos.le,?_⟩⟩
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast deepQ j) pos.le
  rw [eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos.le

/-- All damage around the strike is close to it. -/
theorem by_strike {v c : Time} {y X : ℤ} (wide : Twenty.guarded j.r j.h x a true) (hit : hitAt j.s j.L j.h x a false y v)
    (inX : X ∈ Ten.I j.s.next.B x true) (near : around j v c) (bad : j.h X c ∈ j.L.L.bad) :
    |y-X| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s v c := by
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have iy := Ten.in_I.mp hit.1
  have iX := Ten.in_I.mp inX
  simp only [Bool.false_eq_true,ite_false] at iy
  simp only [ite_true] at iX
  refine Duet.Any.lone_near wide ⟨Ten.in_I.mpr (by simp only [ite_true]; omega),hit.2⟩ ?_ near.1 near.2 bad
  unfold Ten.grip
  rw [abs_lt]
  omega

/-- Two strikes near used columns are one strike: they lie at one colony and at close columns. -/
theorem one_strike {v : Time} {y : ℤ} (wide : Twenty.guarded j.r j.h x a true) (hit : hitAt j.s j.L j.h x a false y v) {o o' : ℤ}
    (uk : 5*k ≤ j.s.Q) (ul : 5*l ≤ j.s.Q) (hk : ¬Free j x v o k) (hl : ¬Free j x v o' l) :
    |o-o'| < (j.s.next.B:ℤ) ∧ (o = o' → l ≤ k+(2*shoulder+950)) := by
  obtain ⟨X,c,iX,aX,bX,nX⟩ := unfree hk
  obtain ⟨Y,d,iY,aY,bY,nY⟩ := unfree hl
  have cX := (by_strike wide hit iX aX bX).1
  have cY := (by_strike wide hit iY aY bY).1
  obtain ⟨pos,big,low⟩ := body_room j
  have kb := low uk
  have lb := low ul
  have rad : (shoulder:ℤ) = 1000000000000000 := rfl
  rw [rad] at nX nY
  unfold Nineteen.place at nX nY
  rw [abs_le] at nX nY
  rw [abs_lt] at cX cY
  refine ⟨by rw [abs_lt]; omega,fun eq => ?_⟩
  subst eq
  by_contra! far
  have : ((k:ℤ)+(2*1000000000000000+950)+1)*(j.s.B:ℤ) ≤ (l:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by
      have : (shoulder:ℕ) = 1000000000000000 := rfl
      omega) pos.le
  rw [add_mul,add_mul] at this
  omega

/-- **One mask for a colony and both its neighbours, at all dates of the guard.** -/
theorem broad_mask {v : Time} {y : ℤ} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a false y v) (site : Fin 3 → ℤ) (apart : ∀ m n, m ≠ n → (j.s.next.B:ℤ) ≤ |site m-site n|) :
    ∃ scar, ∀ n, Broad j x v scar (site n) := by
  let A := Ribbon.receiver305 g
  let W := 54*j.s.P
  have sz : 2*shoulder+3000 ≤ W := shoulder_symbol A.scale A.margins.smallGap
  have pos : 0 < W := by omega
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have used {p bit : ℕ} (hp : p < checks j.s+8) (hb : bit < W) : 5*(W*p+bit) ≤ j.s.Q := by
    have high := Nat.mul_le_mul_right W (show p+1 ≤ checks j.s+8 from hp)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
    omega
  by_cases h : ∃ k m, 5*k ≤ j.s.Q ∧ ¬Free j x v (site m) k
  · obtain ⟨m,uk,bad⟩ := Nat.find_spec h
    let z := Nat.find h
    refine ⟨fun n => if n = 0 then 0 else z/W,fun n => ⟨rfl,fun p away hp bit hb => ?_⟩⟩
    by_contra no
    have ul := used hp hb
    have first : z ≤ W*p+bit := Nat.find_min' h ⟨n,ul,no⟩
    obtain ⟨close,same⟩ := one_strike wide hit uk ul bad no
    have eq : m = n := by
      by_contra ne
      exact (apart m n ne).not_gt close
    have last := same (by rw [eq])
    apply away 1
    change z/W ≤ p ∧ p < z/W+2
    have col : (W*p+bit)/W = p := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hb,add_zero]
    constructor
    · rw [← col]; exact Nat.div_le_div_right first
    have : (W*p+bit)/W ≤ (z+W)/W := Nat.div_le_div_right (by change W*p+bit ≤ z+(2*shoulder+950) at last; omega)
    rw [col,Nat.add_div_right _ pos] at this
    omega
  push Not at h
  exact ⟨fun _ => 0,fun n => ⟨rfl,fun p _ hp bit hb => h _ n (used hp hb)⟩⟩

/-- The place of a used column. -/
theorem Broad.inner (_h : Broad j x v₀ scar o) {p bit : ℕ} (away : Twenty.outside scar p) (hp : p < checks j.s+8)
    (hb : bit < 54*j.s.P) : 2*shoulder ≤ 54*j.s.P*p+bit ∧ 11*(54*j.s.P*p+bit) ≤ 2*j.s.Q := by
  let A := Ribbon.receiver305 g
  let W := 54*j.s.P
  have sz : 2*shoulder+3000 ≤ W := shoulder_symbol A.scale A.margins.smallGap
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have far : 2 ≤ p := by
    have left : ¬(scar 0 ≤ p ∧ p < scar 0+2) := away 0
    rw [_h.1] at left
    omega
  have low := Nat.mul_le_mul_left W far
  have high := Nat.mul_le_mul_right W (show p+1 ≤ checks j.s+8 from hp)
  change bit < W at hb
  change 2*shoulder ≤ W*p+bit ∧ 11*(W*p+bit) ≤ 2*j.s.Q
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  omega

/-- **The mask fits a colony newly made**: its columns are far from all damage since any recent date. -/
theorem Broad.strip (h : Broad j x v₀ scar o) (near : |o-x| ≤ 2*(j.s.next.B:ℤ)) {c d : Time}
    (lo : v₀+4*j.s.high ≤ c+5*j.s.next.high) (hi : d+3*j.s.high < v₀+5*j.s.next.high) {p bit : ℕ}
    (away : Twenty.outside scar p) (hp : p < checks j.s+8) (hb : bit < 54*j.s.P) :
    inside j.s (54*j.s.P*p+bit) 1000000000000000 ∧ j.cleanStrip o (54*j.s.P*p+bit) 1000000000000000 c d := by
  obtain ⟨low',high'⟩ := h.inner away hp hb
  have free := h.2 p away hp bit hb
  set i := 54*j.s.P*p+bit with ei
  have huge := deepQ j
  have sho : shoulder = 1000000000000000 := rfl
  have mid : inside j.s i 1000000000000000 := by unfold Stage.inside; omega
  refine ⟨mid,fun k ak t date => Fourteen.cover (M:=j.M) fun q lq hq hurt => ?_⟩
  obtain ⟨X,iX,bad⟩ := hurt
  obtain ⟨pos,big,_⟩ := body_room j
  have eq : (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B := by exact_mod_cast (limits j.s).1
  unfold Stage.around at ak
  have kB : 0 ≤ (k:ℤ)*j.s.B ∧ 3*((k:ℤ)*j.s.B) ≤ j.s.next.B := by
    refine ⟨mul_nonneg (Int.natCast_nonneg _) pos.le,?_⟩
    rw [eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  have iX' : X ∈ Ten.I j.s.B (Nineteen.place j.s o k) true := iX
  have in' := Ten.in_I.mp iX'
  simp only [ite_true] at in'
  unfold Nineteen.place at in'
  rw [abs_le] at near
  have lq' : t < q+4*j.s.high := lq
  have hq' : q ≤ t+3*j.s.high := hq
  have when' : around j v₀ q := by
    obtain ⟨l,r⟩ := date
    constructor
    · rify at lo l lq' ⊢; linarith only [lo,l,lq']
    · exact (hq'.trans (add_le_add_left r _)).trans_lt hi
  have far := free X q (Ten.in_I.mpr (by simp only [ite_true]; omega)) when' bad
  have d1 : (k:ℤ)*j.s.B ≤ (i:ℤ)*j.s.B+(shoulder:ℤ)*j.s.B := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by omega) pos.le
  have d2 : (i:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B+(shoulder:ℤ)*j.s.B := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by omega) pos.le
  unfold Nineteen.place at far
  rw [add_mul] at far
  refine far.not_ge (abs_le.mpr ⟨?_,?_⟩) <;> omega

/-- The mask covers every window of its colony under the same guard. -/
theorem Broad.covers (h : Broad j x v₀ scar o) {e : j.RecoveryWindow} (ey : e.y = o)
    (lo' : v₀ ≤ e.a+3*j.s.next.high) (hi' : e.a+3*j.s.next.high < v₀+5*j.s.next.high) (near : |o-x| ≤ 2*(j.s.next.B:ℤ)) : Covers e scar := by
  subst ey
  have huge : 100000000000 ≤ j.s.Q := wideQ j
  have rad : radius = 1000000063 := rfl
  have sho : shoulder = 1000000000000000 := rfl
  refine ⟨h.1,fun p away hp bit hb => ?_⟩
  have free := h.2 p away hp bit hb
  obtain ⟨lo,hi⟩ := h.inner away hp hb
  have mid : inside j.s (54*j.s.P*p+bit) radius := by unfold Stage.inside; omega
  refine ⟨mid,fun l near' t date => ?_⟩
  by_contra no
  have ln := (around.inner mid near').2
  obtain ⟨X,c,hX,nX⟩ := hit_of e ⟨by omega,t,date,no⟩
  obtain ⟨pos,big,low⟩ := body_room j
  unfold Stage.around at near'
  have lb := low (n:=l) (by omega)
  have ib := low (n:=54*j.s.P*p+bit) (by omega)
  unfold Nineteen.place at nX
  rw [abs_le] at nX near
  have iX := Ten.in_I.mp hX.1
  simp only [Bool.false_eq_true,ite_false] at iX
  have far := free X c (Ten.in_I.mpr (by simp only [ite_true]; omega)) (around_of lo' hi' hX.2.1) hX.2.2
  have d1 : (l:ℤ)*j.s.B ≤ ((54*j.s.P*p+bit:ℕ):ℤ)*j.s.B+(radius:ℤ)*j.s.B := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by omega) pos.le
  have d2 : ((54*j.s.P*p+bit:ℕ):ℤ)*j.s.B ≤ (l:ℤ)*j.s.B+(radius:ℤ)*j.s.B := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by omega) pos.le
  have d3 : (radius:ℤ)*j.s.B ≤ (shoulder:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  unfold Nineteen.place at far
  rw [add_mul] at far
  refine far.not_ge (abs_le.mpr ⟨?_,?_⟩) <;> omega

/-- The same columns are away from all strikes of the period before a capture. -/
theorem Broad.away (h : Broad j x v₀ scar o) {oA oV u w : Time} {q : j.RecoveryWindow} (H : Between j o oA oV u w)
    (qy : q.y = o) (qa : q.a = oA)
    (lo' : v₀ < oA+3*j.s.next.high) (hi' : oA+3*j.s.next.high < v₀+5*j.s.next.high) (near : |o-x| ≤ 2*(j.s.next.B:ℤ)) :
    ∀ p, Twenty.outside scar p → p < checks j.s+8 → ∀ bit, bit < 54*j.s.P → Away o oV q u (54*j.s.P*p+bit) := by
  intro p away hp bit hb
  have huge : 100000000000 ≤ j.s.Q := wideQ j
  have rad : radius = 1000000063 := rfl
  have sho : shoulder = 1000000000000000 := rfl
  obtain ⟨mid,clean⟩ := (h.covers qy (qa ▸ lo'.le) (qa ▸ hi') near).2 p away hp bit hb
  obtain ⟨lo,hi⟩ := h.inner away hp hb
  refine ⟨mid,clean,fun X c st => ?_,by omega,by omega⟩
  obtain ⟨pos,_,_⟩ := body_room j
  have act := (H.band X st.1 c st.2.1 st.2.2.1).1
  have site := st.1
  unfold Stage.reach at site
  rw [abs_le] at near
  have far := h.2 p away hp bit hb X c (Ten.in_I.mpr (by simp only [ite_true]; omega)) (around_of lo'.le hi' act) st.2.2.2
  refine le_trans ?_ far.le
  exact mul_le_mul_of_nonneg_right (by omega) pos.le

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.broad_mask
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.moved_guard
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.Broad.away
