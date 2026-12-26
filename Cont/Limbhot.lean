module

public import Cont.Limblast
public import Cont.Overarm

/-! **A full young arm comes to its last age.** The chain lasts until one of its cells is at the last age (`arm_lasts`), and the
ages of a chain which lasts climb (`strip_over`). So such a date comes. The root counts for the climb only while it is near its
own last age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m q : ℕ} {D : Bool}

theorem pit_spot (j : Stage p d) (z : ℤ) (D : Bool) (m : ℕ) : Ext.spot j (pt j z (pit j D 0)) D ((m:ℕ):ℤ) = pt j z (pit j D m) := by
  unfold Ext.spot pt
  cases D <;> simp only [pit,sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem limb_ext (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) :
    Ext.ageAt j (pt j z (pit j D 0)) D a m n = limbAge j z a D m n := by
  unfold Ext.ageAt
  rw [pit_spot]
  rfl

theorem limbArm.ext (h : limbArm j z a D m n) : Ext.onAt j (pt j z (pit j D 0)) D a m n := by
  unfold Ext.onAt
  rw [pit_spot]
  refine ⟨.inr h.1,?_⟩
  have ad : ((j.data (pt j z (pit j D m)) (date a n)).repair.addr.val:ℤ) = pit j D m+sign D*j.s.Q := h.2.1
  rw [ad]
  unfold away
  cases D <;> simp only [pit,sign,Bool.false_eq_true,ite_false,ite_true] <;> ring

/-- **When the root is near its last ages, so is the whole chain.** -/
theorem limbFull.near (F : limbFull j z a D n) (top : linkAt j.s+1 < limbAge j z a D 0 n) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) :
    linkAt j.s+1 ≤ limbAge j z a D m n+m := by
  induction m, m1 using Nat.le_induction with
  | base =>
    by_contra low
    have := (F.root (by omega)).2.1
    simp only [zero_add] at this
    omega
  | succ m m1 ih =>
    have := ih (by omega)
    have := (F.links m m1 mQ).2.1
    omega

/-- The dates in which a chain near its last ages comes to the end. -/
def limbN (j : Stage p d) : ℕ := due j.s.Q (4*j.s.Q) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s

/-- **The last age is reached.** At date e the root is near its last ages or not in the old period any more, the chain is within 4Q of the
end, and after e no root of the old period stands. -/
theorem Clean.arm_hot (C : Clean j z a N) {s e : ℕ} (late : highN j.s ≤ s)
    (full : ∀ q, s ≤ q → q ≤ s+2*highN j.s → limbFull j z a D q) (O : ∀ q, s ≤ q → q ≤ N → limbRun j z a D s q → Outside j z a D q)
    (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (pt j z (pit j D 0)) D (k:ℤ)) a N) {N₁ : ℕ} (sN₁ : s ≤ N₁) (N₁e : N₁ ≤ e)
    (top : linkAt j.s+1 < limbAge j z a D 0 N₁)
    (gone : ∀ n, e ≤ n → n ≤ e+limbN j → Ext.rootAt j (pt j z (pit j D 0)) D a n → limbAge j z a D 0 n+4*j.s.Q < j.s.U)
    (room : e+limbN j ≤ N) :
    ∃ h, s ≤ h ∧ h ≤ e+limbN j ∧ limbFull j z a D h ∧ ∃ m, 1 ≤ m ∧ m ≤ j.s.Q ∧ limbAge j z a D m h = j.s.U-1 := by
  have two := two_le j
  have g1 := grow_place C.fund
  have g3 := big_age C.fund
  have eL : linkAt j.s = j.s.U-2*j.s.Q := rfl
  by_contra none
  push Not at none
  -- no cell of a full chain is at the last age, so the chain is full to the end
  have all : ∀ n, s ≤ n → n ≤ e+limbN j → limbFull j z a D n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro sn nN
      refine C.arm_lasts late full sn (by omega) (fun q x y => O q x (by omega)) fun m m1 mQ q x y => ?_
      have ne := none q x (by omega) (ih q y x (by omega)) m m1 mQ
      have : limbAge j z a D m q < j.s.U := (limb j z a D m q).age.isLt
      omega
  have low : ∀ m, 1 ≤ m → m ≤ j.s.Q → ∀ q, s ≤ q → q ≤ e+limbN j → limbAge j z a D m q < j.s.U-1 := fun m m1 mQ q x y => by
    have ne := none q x y (all q x y) m m1 mQ
    have : limbAge j z a D m q < j.s.U := (limb j z a D m q).age.isLt
    omega
  have base : ∀ m, 1 ≤ m → m ≤ j.s.Q → ∀ q, e ≤ q → q ≤ e+limbN j → j.s.U-4*j.s.Q+1 ≤ limbAge j z a D m q := fun m m1 mQ q x y => by
    have h1 := (all N₁ sN₁ (by omega)).near top m1 mQ
    have h2 := C.limb_mono (D := D) (m := m) mQ (show highN j.s ≤ N₁ by omega) (show N₁ ≤ q by omega) (by omega)
      (fun i u v => .inr ⟨m1,(all i (by omega) (by omega)).arms m m1 mQ⟩) (fun i u v => low m m1 mQ i (by omega) (by omega))
    omega
  generalize hr : pt j z (pit j D 0) = o at *
  have ext (m n : ℕ) : Ext.ageAt j o D (a+e) m n = limbAge j z a D m (e+n) := by
    rw [← limb_ext,hr]
    unfold Ext.ageAt
    rw [Ext.shift_date]
  have sites' : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) (a+e) (limbN j) := fun k kQ => by
    have h := (sites k kQ).shift (r := e) (by omega)
    exact ⟨h.fund,h.warm,fun y hy v l u => h.tests y hy v l (u.trans (date_le.mpr (by omega)))⟩
  have S := Ext.strip sites'
  have gap : ∀ m n, n ≤ limbN j → Ext.onAt j o D (a+e) m n → j.s.U-4*j.s.Q < Ext.ageAt j o D (a+e) m n := by
    intro m n nN on
    have m0 : m ≠ 0 := fun h => S.zero n (h ▸ on)
    have m1 : m ≠ j.s.Q+1 := fun h => S.edge n (h ▸ on)
    have far := (Ext.wing_far on.1).2
    rw [on.2] at far
    rw [ext]
    exact base m (by omega) (by omega) (e+n) (by omega) (by omega)
  have K := Ext.strip_over (g := j.s.U-4*j.s.Q) sites' fun m n nN on => (gap m n nN on).ne'
  refine K.extinct (B0 := j.s.U-4*j.s.Q+1) (fun _ _ _ h => h.2) (fun A n AU x nN h => ?_) (by omega) (m := 1) (n := limbN j) le_rfl (by omega)
    ?_ le_rfl ?_
  · exfalso
    have old := h.2
    have rt : Ext.rootAt j o D a (e+n) := by
      have h1 := h.1
      unfold Ext.rootAt at h1 ⊢
      rwa [Ext.shift_date] at h1
    rw [ext] at old
    have := gone (e+n) (by omega) (by omega) rt
    omega
  · unfold limbN
    have h : due j.s.Q (j.s.U-1-(j.s.U-4*j.s.Q+1)) j.s.Q ≤ due j.s.Q (4*j.s.Q) j.s.Q := by
      unfold due
      have : j.s.U-1-(j.s.U-4*j.s.Q+1) ≤ 4*j.s.Q := by omega
      omega
    have := Nat.mul_le_mul_right (highN j.s) h
    omega
  · have x := (all (e+limbN j) (by omega) (by omega)).arms 1 le_rfl (by omega)
    have on := x.ext
    rw [hr] at on
    refine ⟨?_,?_⟩
    · unfold Ext.onAt at on ⊢
      rwa [Ext.shift_date]
    · rw [ext]; exact base 1 le_rfl (by omega) _ (by omega) le_rfl

end
end Gacs.Paper.SteadyBirth
