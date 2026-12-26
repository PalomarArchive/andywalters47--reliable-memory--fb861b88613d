module

public import Gacs.Paper.S11.Choice

/-! Carry the bottom case of Example 10.17 to the
latent initial states of p.217. The clean letters all
have bodies at the bottom, including latent ones. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Base Alphabet)
open Strong (Word Table Near)
open Seven (MarkedRule timeMark Paths fair)

variable {q : ℕ} (sleep : Set (Word (q+1))) (fit : Word (q+1) → Word (q+1) → Prop) {Tr : MarkedRule q} (m : timeMark Tr)

def firstAlphabet : Alphabet (Base q) (Word q × Bool) where
  vacancy := (Ten.base q).vacancy
  bad := (Ten.base q).bad
  holes := (Ten.base q).holes
  fields := (Ten.base q).fields
  latent := {s | s.2 = false ∧ s.1 ∈ sleep}
  fits a b := fit a.1 b.1
  sleeping _ h a := Bool.false_ne_true (h.1.symm.trans a)

include m in
/-- A choice of clean letters as latent satisfies the
formal robust rule requirements at the bottom. A clean
vacant neighbor is impossible there. -/
theorem sleep_rules : Ten.Rules (firstAlphabet sleep fit) (Ten.baseTr Tr) := by
  have r := Ten.base_rules Tr m
  refine ⟨r.adjacency,r.marked,?_,?_,r.cling⟩
  · intro u s out absent _
    exact False.elim (absent out.1.1)
  · intro u v j _ b _ _ _ _ vacant
    exact False.elim (vacant (b.2 j))

variable (f : Layout) {η : ℝ} (e : 0 < η) (s : η ≤ threshold f.R)

def firstRobust : Rob (Base q) (Word q × Bool) where
  L := firstAlphabet sleep fit
  Tr := Ten.baseTr Tr
  B := B f.R 0
  P := period f.large 0
  ε := error f.R η 0
  ε' := bias f.R η 0
  width := Nat.one_pos
  noise := ⟨(positive f.large e 0).1.le,price_small f.large e s 0⟩
  bias := by
    obtain ⟨z,h⟩ := bias_tiny f.large e s 0
    have u : (23:ℝ) ≤ f.R := by exact_mod_cast f.large
    exact ⟨z,h.le.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))⟩
  rules := sleep_rules sleep fit m

include e s in
/-- The first price and bias use η, with 4η ≤ 1/2. -/
theorem bottom_small : 4*η ≤ 1/2 :=
  (norm_covers f.large e 0).2.trans (half f.large e s 0)

include m e s in
/-- At the physical bottom the occupied and vacant predicates are
unchanged. The visibility clause can affect only the two birth tests.
Neither has a vacant position inside a clean bottom window. -/
theorem firstEvent (i : Ten.Computation) (x : ℤ) (a : Time) :
    (firstRobust sleep fit m f e s).event (Ten.mark Tr) (.comp i x a) =
      {w | Ten.broken Tr w x a i} := by
  have unit : period f.large 0 = Ten.one := by
    simp only [period,Ten.one,lower,upper,Nat.cast_one]
  change {w | Ten.violation (firstAlphabet sleep fit) (Ten.baseTr Tr) 1 (period f.large 0) (Ten.mark Tr w) x a i} = _
  rw [unit]
  ext w
  cases i with
  | newborn =>
    constructor
    · rintro ⟨guard,v,stamp,_⟩
      exact (Ten.no_date0 (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard v stamp).elim
    · exact fun e => (Ten.prohibited m (by simp) e).elim
  | noBirth =>
    constructor
    · rintro ⟨guard,_,empty,_⟩
      exact (empty a le_rfl le_self_add
        (Ten.occupied_time (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard
          (Ten.active_after le_rfl le_self_add))).elim
    · exact fun e => (Ten.prohibited m (by simp) e).elim
  | trans =>
    -- the transition does not read the contact bits
    have near (t : Time) (j : Bool) :
        ((Ten.neighborhood (firstAlphabet sleep fit) 1 (atTime (Ten.mark Tr w) t) x).side j) =
          ((Ten.neighborhood (Ten.base q) 1 (atTime (Ten.mark Tr w) t) x).side j) := by
      change (Ten.port (firstAlphabet sleep fit) 1 _ x j).1 = (Ten.port (Ten.base q) 1 _ x j).1
      by_cases h : ∃ y, Ten.neighbor (Ten.base q) 1 (atTime (Ten.mark Tr w) t) x j y
      · have h' : ∃ y, Ten.neighbor (firstAlphabet sleep fit) 1 (atTime (Ten.mark Tr w) t) x j y := h
        rw [Ten.port,Ten.port,dite_eq_left h,dite_eq_left h']
        rfl
      have h' : ¬∃ y, Ten.neighbor (firstAlphabet sleep fit) 1 (atTime (Ten.mark Tr w) t) x j y := h
      rw [Ten.port,Ten.port,dite_eq_right h,dite_eq_right h']
      rfl
    have same (t : Time) (z : Base q) :
        Ten.produced (firstAlphabet sleep fit) (Ten.baseTr Tr)
          (Ten.neighborhood (firstAlphabet sleep fit) 1 (atTime (Ten.mark Tr w) t) x) z ↔
        Ten.produced (Ten.base q) (Ten.baseTr Tr) (Ten.neighborhood (Ten.base q) 1 (atTime (Ten.mark Tr w) t) x) z := by
      unfold Ten.produced Ten.clean Ten.baseTr
      rw [funext (near t)]
      exact Iff.rfl
    exact and_congr Iff.rfl (or_congr (exists_congr fun u => exists_congr fun v => and_congr Iff.rfl
      (not_congr (exists_congr fun t => and_congr Iff.rfl (and_congr Iff.rfl (same t _))))) Iff.rfl)
  | _ => exact Iff.rfl

include m e s in
/-- All real-interval robust tests are observable on
the actual augmented path after declaring the latent set. -/
theorem firstObservable : Ten.Observable (firstRobust sleep fit m f e s) (Ten.mark Tr) :=
  ⟨(Ten.base_view Tr).observations (Ten.base_positive Tr) _,
    fun i x a => by
      rw [firstEvent]
      exact (Ten.base_observable m e.le (bottom_small f e s)).computation i x a⟩

include m e s in
/-- The actual PCA funds the robust computations and
restoration jointly for the first level with latent letters. -/
theorem firstPaid {A : Seven.Wide.Noise (q+1)} (h : Seven.Nearby Tr A η) :
    Seven.paid A ((firstRobust sleep fit m f e s).tests (Ten.mark Tr) (firstObservable sleep fit m f e s)) := by
  have unit : period f.large 0 = Ten.one := by
    simp only [period,Ten.one,lower,upper,Nat.cast_one]
  have size : (firstRobust sleep fit m f e s).size = Ten.bottomSize := by
    simp only [Ten.Rob.size,firstRobust,unit,Ten.bottomSize,Ten.one,B,NNReal.coe_one]
  have price : (firstRobust sleep fit m f e s).ε = 4*η := by
    simp [firstRobust,error]
  apply Ten.joint
  · have r := Ten.base_restores h e.le
    rw [size,price]
    exact r
  · intro i x a
    have t : (firstRobust sleep fit m f e s).ε' = η := by simp [firstRobust,bias]
    rw [t,firstEvent]
    have c := Ten.base_computation m h i x a
    change Seven.covers A (Seven.region (Ten.W (B f.R 0) (period f.large 0).upper x a (Ten.wide i))) _ _
    rw [unit]
    exact c

/-- Every homogeneous start chosen from the latent
letters is a full line of latent states at time zero. -/
theorem latent_start {w : Paths (q+1)} {b : Word (q+1)} (a : b ∈ sleep)
    (u : homogeneous b (hold w)) (x : ℤ) :
    Ten.mark Tr w x 0 ∈ (firstAlphabet sleep fit).latent := by
  rw [Ten.marked_start Tr u]
  exact ⟨rfl,a⟩

end
end Gacs.Paper.Eleven
