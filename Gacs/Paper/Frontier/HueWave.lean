module

public import Gacs.Paper.Frontier.HueGeneration
public import Gacs.Paper.Frontier.HueBorn
public import Gacs.Paper.Frontier.HueArmHome
public import Gacs.Paper.Frontier.HueFar

/-! §21.12. How a color passes from body to body at the lower level. The first member of a color on a clean body needs either
a germ of this color at its center place almost a full period of ages earlier, or a first member of this color on an adjacent body
about half a lower period of the next level earlier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o y : ℤ} {v t q r z : Time} {m : ℕ}

open Stage Cradle.Splice Ridge
open Spine (edge)
variable {D d : Bool}

/-- `generation`, read at the first member of the color. -/
theorem firstBefore (init : j.startBirth) (dry : Dry (g:=g) j o t)
    (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (here : Owned j o (pitch j o (edge j.s D m)) t d)
    (old : Gap15.growAt j.s ≤ posAge j (pitch j o (edge j.s D m)) t) :
    ∃ y z, z ≤ t ∧ Cradle.Splice.First j o y z d ∧
      2*z+j.s.next.low ≤ 2*t+3600*((j.s.Q:Time)*j.s.high) := by
  obtain ⟨y,z,zt,born⟩ := Cradle.Splice.first j here
  obtain ⟨y₀,b₀,owner₀,near⟩ := first_gap (Spine.Passage.Chain.Seen.dryEarlier dry zt) born
  obtain ⟨y₁,b,owner⟩ := latest here.1
  have order : b₀ ≤ b := owner.2.2 _ _ (owner₀.2.1.trans zt) owner₀.1
  have fee := Spine.Passage.Chain.Seen.halfToll init dry owner on area here.1 old
  rw [mul_assoc] at near
  refine ⟨y,z,zt,born,?_⟩
  rify at near order fee ⊢
  linarith only [near,order,fee]

/-- The length of a germ period from age 0 to the last age, at 132 lower dwells an age. -/
def germPeriod (s : Level) : Time := ((_root_.Gacs.Paper.Twelve.p₁*(s.U-1):ℕ):Time)*s.low

/-- The neighboring body from which an arm of direction D comes. -/
def behind (j : MachineStage g) (o : ℤ) (D : Bool) : ℤ := o-sign D*((j.s.Q:ℤ)*j.s.B)

theorem portPlace : Pressure.body j (axis j o) (port j D) =
    pitch j (behind j o D) (edge j.s (!D) 0) := by
  have Q := reach_modulus j.s
  have last : ((j.s.Q-1-0:ℕ):ℤ) = (j.s.Q:ℤ)-1 := by omega
  unfold Pressure.body axis pitch Nineteen.place behind port edge
  cases D
  · simp [sign]
    ring
  simp only [sign,Bool.not_true,Bool.false_eq_true,↓reduceIte,last]
  ring

/-- A member read at the entry port belongs to the neighboring body. -/
theorem portOwned (mem : (col j (axis j o) (port j D) t).kind = .member)
    (raw : (col j (axis j o) (port j D) t).repair.addr.val = port j D+sign D*j.s.Q)
    (ink : (col j (axis j o) (port j D) t).core.val.color = d) :
    Owned j (behind j o D) (pitch j (behind j o D) (edge j.s (!D) 0)) t d := by
  rw [←portPlace]
  refine ⟨⟨?_,mem⟩,ink⟩
  change Pressure.body j (axis j o) (port j D) -
    (col j (axis j o) (port j D) t).repair.addr.val*j.s.B = _
  rw [raw]
  unfold Pressure.body axis behind
  ring

/-- Where the first member of a color on a clean body comes from, with the time paid. -/
theorem wave (init : j.startBirth)
    (ground : ∀ i : Address j.s, ∀ v ≤ t,
      Fourteen.guard j.M j.h (Pressure.body j (axis j o) i.val) v true)
    (dry : ∀ D, Dry (g:=g) j (behind j o D) t) (dry₀ : Dry (g:=g) j o t)
    (born : Cradle.Splice.First j o y t d) :
    (∃ v, v+germPeriod j.s < t ∧ (j.data (axis j o) v).kind = .germ ∧
      (j.data (axis j o) v).core.val.color = d) ∨
    ∃ D y z, z < t ∧ Cradle.Splice.First j (behind j o D) y z d ∧
      2*z+j.s.next.low ≤ 2*t+3600*((j.s.Q:Time)*j.s.high) := by
  obtain ⟨k,ok,_,q,qt,ink,last,(⟨germ,seat⟩|⟨D,grow,raw⟩)⟩ := firstSource init dry₀ born
  · left
    by_contra! none
    let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
    have at' : col j (axis j o) i.val q = j.data (pitch j o k) q := by unfold col;rw [atPitch]
    have fee := investedInk (a:=t-germPeriod j.s) (d:=d) init
      (fun i u h => ground i u (h.trans qt.le)) (fun v vt live => none v (lt_tsub_iff_right.mp vt) live) i
      (by rw [at'];exact germ) (by rw [at'];exact Subtype.ext seat) (by rw [at'];exact ink)
    rw [at'] at fee
    have ticks : _root_.Gacs.Paper.Twelve.p₁*(j.s.U-1) ≤ ticksAt (j.data (pitch j o k) q) := by
      unfold ticksAt
      rw [last]
      exact Nat.le_add_right _ _
    have cost : germPeriod j.s ≤ (ticksAt (j.data (pitch j o k) q):Time)*j.s.low :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ticks) zero_le
    exact (le_tsub_add.trans ((add_le_add_right cost _).trans fee)).not_gt qt
  right
  have kind : (j.data (pitch j o k) q).kind = .growth D := grow
  obtain ⟨u,uq,mem,place,tint,late⟩ := armIssuer init (Spine.Passage.Chain.Seen.dryEarlier dry₀ qt.le)
    ok raw kind
  rw [ink] at tint
  have owner := portOwned mem place tint
  have ut := uq.trans qt
  have Q := reach_modulus j.s
  have area : sector j.s (behind j o D) (pitch j (behind j o D) (edge j.s (!D) 0)) (!D) := by
    refine ⟨(edge j.s (!D) 0:ℕ),rfl,?_,?_⟩
    · cases D <;> simp [edge,innerAddr] <;> omega
    cases D <;> simp [edge,Twelve.center] <;> omega
  have old : Gap15.growAt j.s ≤ posAge j (pitch j (behind j o D) (edge j.s (!D) 0)) u := by
    rw [←portPlace]
    exact late.le
  obtain ⟨y',z,zu,first,fee⟩ := firstBefore init (Spine.Passage.Chain.Seen.dryEarlier (dry D) ut.le)
    (by omega) area owner old
  exact ⟨D,y',z,zu.trans_lt ut,first,fee.trans (by gcongr)⟩

/-- The next lower period in ages of this level. -/
theorem lowerPeriod (s : Level) :
    s.next.low ≤ ((132*s.U:ℕ):Time)*s.low ∧ ((66*s.U:ℕ):Time)*s.low ≤ s.next.low := by
  have top := (large_factors s.plan.large s.n).2.1
  have eq := _root_.Gacs.Paper.Twelve.elapsed s
  have base := (base_factors s.plan.large s.n).2
  norm_num [_root_.Gacs.Paper.Twelve.p₁,_root_.Gacs.Paper.Twelve.p₀] at eq
  have size : loFactor s.plan.R s.n ≤ 132*s.U := top.trans_eq eq
  have half : 66*s.U ≤ loFactor s.plan.R s.n := by
    have a : _root_.Gacs.Paper.Eleven.U s.plan.R s.n ≤ 2*loFactor s.plan.R s.n := by
      unfold _root_.Gacs.Paper.Eleven.U loFactor
      obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 2 ≤ P s.plan.R s.n by omega)
      rw [h,show 2+k-1 = k+1 by omega]
      nlinarith [Nat.zero_le (s.plan.R*Q s.plan.R s.n*k)]
    omega
  have shape : (s.next.low:Time) = (loFactor s.plan.R s.n:Time)*s.low := by
    change (↑(_root_.Gacs.Paper.Eleven.lower s.plan.R (s.n+1)):Time) =
      _*(↑(_root_.Gacs.Paper.Eleven.lower s.plan.R s.n):Time)
    rw [_root_.Gacs.Paper.Eleven.lower,Nat.cast_mul,mul_comm]
  rw [shape]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr half) zero_le⟩

#print axioms wave
#print axioms lowerPeriod

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
