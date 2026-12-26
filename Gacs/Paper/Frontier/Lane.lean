module

public import Gacs.Paper.Frontier.Queries

/-! §16.4 → §20.2. A vertical track away from the single possible island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- Every row has room for two disjoint 135-pitch strips. -/
theorem broad (s : Level) : 44100 ≤ s.Q := by
  have big := s.plan.large
  have dv : 210 ∣ s.plan.R := dvd_trans (dvd_mul_right _ _) s.plan.aligned
  have bound := Nat.le_of_dvd (by omega : 0 < s.plan.R) dv
  exact (Nat.pow_le_pow_left bound 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ s.n+2))

namespace Closed
variable (e : j.Closed)

/-- Every time between these two decoded switches belongs to the same
five-period test window. -/
theorem active (l : e.u ≤ t) (r : t ≤ e.v) :
    Ten.active j.s.next.high e.a t :=
  ⟨lt_of_lt_of_le e.watched.2.2.1.1 (add_le_add_left l _),
    r.trans e.watched.2.2.2.1.2⟩

/-- In the upper body during one observed interval two lower damage
points have horizontal separation strictly below fifteen lower widths.
Otherwise both survive the prescribed lift and the watch is impossible. -/
theorem local_damage {z w : ℤ}
    (zi : z ∈ body e.y j.s.next.B) (wi : w ∈ body e.y j.s.next.B)
    (ta : Ten.active j.s.next.high e.a t) (ra : Ten.active j.s.next.high e.a r)
    (bt : j.h z t ∈ j.M.L.bad) (br : j.h w r ∈ j.M.L.bad) :
    Restore.near (12*j.s.B) z w := by
  have linked : Ten.link (Eleven.size j.s.plan.large (j.s.n+1))
      (Ten.point z t) (Ten.point w r) := by
    constructor
    · change Restore.near (Ten.grip j.s.next.B) z w
      change e.y ≤ z ∧ z < e.y+j.s.next.B at zi
      change e.y ≤ w ∧ w < e.y+j.s.next.B at wi
      unfold Restore.near Ten.grip
      omega
    · have same : ∀ {a h i k : Time}, Ten.active h a i → Ten.active h a k →
          Ten.within (5*(h:ℝ)) (-(i:ℝ)) (-(k:ℝ)) := by
        rintro a h i k ⟨il,iu⟩ ⟨kl,ku⟩
        unfold Ten.within
        rw [← NNReal.coe_lt_coe] at il kl
        rw [← NNReal.coe_le_coe] at iu ku
        push_cast at il kl iu ku
        constructor <;> linarith only [il,kl,iu,ku]
      have q := same ta ra
      unfold Level.high Level.next at q
      push_cast at q
      exact q
  by_contra apart
  apply e.watched.1 t ta
  refine ⟨z,e.watched.2.1 zi,(Nineteen.marked_iff j.r j.h z t).mpr
    ⟨(Ten.damage_iff _ _ z t).mpr bt,?_⟩⟩
  intro A island _ za
  have wa := (Ten.far_iff _ _ _).mp island.2.2 _ za _
    ((Ten.damage_iff _ _ w r).mpr br) linked
  exact apart (Ten.island_span island za wa)


/-- Two possible interior columns, each with room for the two directed
pulse tests and their guard collars. -/
def lane (side : Bool) : ℤ := e.y+(center j.s+(if side then 76 else -76))*j.s.B

def strip (side : Bool) (z : ℤ) :=
  e.lane side-68*j.s.B ≤ z ∧ z ≤ e.lane side+68*j.s.B

def free (side : Bool) :=
  ∀ z, e.strip side z → ∀ t ∈ Set.Icc e.u e.v, j.h z t ∉ j.M.L.bad

theorem inside {side : Bool} {z : ℤ} (w : e.strip side z) :
    z ∈ body e.y j.s.next.B := by
  have q := broad j.s
  have b : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have lower : (144:ℤ) ≤ center j.s := by unfold center; omega
  have upper : center j.s + 145 ≤ j.s.Q := by unfold center; omega
  have l := mul_le_mul_of_nonneg_right lower b.le
  have h := mul_le_mul_of_nonneg_right upper b.le
  change e.y ≤ z ∧ z < e.y+j.s.next.B
  rw [(limits j.s).1,Nat.cast_mul]
  unfold strip lane at w
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at w <;>
    constructor <;> linarith only [w,l,h,b]

/-- Pick one column for the entire clock trace, regardless of the number
of points in the island. This does not yet assert a colony survives there. -/
theorem either_free : ∃ side, e.free side := by
  by_cases h : e.free false
  · exact ⟨_,h⟩
  unfold free at h
  push Not at h
  obtain ⟨z,zi,t,tl,bt⟩ := h
  refine ⟨true,?_⟩
  intro w wi r rl br
  have near := (e.local_damage (e.inside zi) (e.inside wi)
    (e.active tl.1 tl.2) (e.active rl.1 rl.2) bt br).2
  have b : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  simp only [strip,lane,Bool.false_eq_true,ite_false,ite_true] at zi wi
  linarith only [near,zi,wi,b]

/-- All the lower tests used by a member within 63 pitches of that
column are guarded, including the full read and forward margins. -/
theorem guarded {side : Bool} (ok : e.free side)
    (lo : e.lane side-63*j.s.B ≤ x) (hi : x ≤ e.lane side+63*j.s.B)
    (first : e.u+4*j.M.P.upper ≤ t) (last : t+3*j.M.P.upper ≤ e.v) :
    Fourteen.guard j.M j.h x t true := by
  apply Fourteen.cover
  rintro w early late ⟨z,hz,hurt⟩
  have pos := Ten.in_I.mp hz
  change 10*x-31*j.s.B ≤ 10*z ∧ 10*z < 10*x+41*j.s.B at pos
  have band : e.strip side z := by unfold strip; omega
  exact ok z band w ⟨(lt_of_add_lt_add_right (first.trans_lt early)).le,late.trans last⟩ hurt

end Closed

end Stage
end
end Gacs.Paper.Frontier
