module

public import Gacs.Paper.Frontier.Straight23
public import Gacs.Paper.Frontier.Near23

/-! §18. Building a route with a seam off the grid. Cells stand one width apart on each side of
the seam; across it they stand between one and two widths apart. This is the general position of
two neighbouring colonies: an arm grown from one meets the other wherever it stands. With no
leftover it is `straight`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23
set_option maxRecDepth 4600
set_option maxHeartbeats 800000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

section steps
variable {a j} {w : Way} {first : ℤ} {gap : ℕ}
    (base : ∀ i, w.site i = first + dir w.k * ((i:ℤ) * (j.s.B:ℤ) + (if i < w.seam then 0 else (gap:ℤ))))
include base

theorem fore' (i : ℕ) (h : i+1 ≠ w.seam) : Gap15.near j.A (w.site i) w.k = w.site (i+1) := by
  rw [base i,base (i+1)]
  unfold Gap15.near Ten.shift dir
  rw [show j.A.M.B = j.s.B from rfl]
  have e : (if i+1 < w.seam then (0:ℤ) else (gap:ℤ)) = if i < w.seam then 0 else (gap:ℤ) := by
    split <;> split <;> first | rfl | omega
  rw [e]
  cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> push_cast <;> ring

theorem back' (i : ℕ) (h : i+1 ≠ w.seam) : Gap15.near j.A (w.site (i+1)) (!w.k) = w.site i := by
  rw [base i,base (i+1)]
  unfold Gap15.near Ten.shift dir
  rw [show j.A.M.B = j.s.B from rfl]
  have e : (if i+1 < w.seam then (0:ℤ) else (gap:ℤ)) = if i < w.seam then 0 else (gap:ℤ) := by
    split <;> split <;> first | rfl | omega
  rw [e]
  cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false] <;>
    push_cast <;> ring

theorem across (i : ℕ) (h : i+1 = w.seam) :
    w.site (i+1) = w.site i + dir w.k * ((j.s.B:ℤ) + gap) := by
  rw [base i,base (i+1)]
  rw [ite_eq_left (by omega : i < w.seam),ite_eq_right (by omega : ¬ i+1 < w.seam)]
  push_cast; ring

end steps

/-- §18. A line of cells one width apart, with one leftover of less than a width at the seam,
is a route. -/
theorem bent (w : Way) {lo hi : Time} (first : ℤ) (gap : ℕ) (small : gap < j.s.B)
    (form : w.Shape j.s) (touch : w.n = 2*j.s.Q → ∀ i, i+1 = w.seam → ∀ t ∈ Set.Icc lo hi,
      w.touch = decide (gap = 0 ∧ (j.A.F (j.h (w.site i) t)).color = (j.A.F (j.h (w.site (i+1)) t)).color))
    (ink : ∀ i, i+1 < w.n → i+1 ≠ w.seam → ∀ t ∈ Set.Icc lo hi,
      (j.A.F (j.h (w.site i) t)).color = (j.A.F (j.h (w.site (i+1)) t)).color)
    (base : ∀ i, w.site i = first + dir w.k * ((i:ℤ) * (j.s.B:ℤ) + (if i < w.seam then 0 else (gap:ℤ))))
    (live : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, (j.A.F (j.h (w.site i) t)).kind.live)
    (tests : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, guard j.M j.h (w.site i) t true)
    (young : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, ageAt j (w.site i) t < j.s.process)
    (address : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
      ((j.cell (j.h (w.site i) t)).2.core.val.addr.val:ℤ) = Mail.place j.s w.k (w.loc j.s i))
    (member : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
      ((j.cell (j.h (w.site i) t)).2.kind = .member ↔
        (w.active = true ∧ i < j.s.Q) ∨ w.n-j.s.Q ≤ i))
    (quiet : w.active = false → ∀ t ∈ Set.Icc lo hi,
      edge j.s (rowAt a j (w.site 0) t).center.here ((rowAt a j (w.site 0) t).side (!w.k)).here
        (!w.k) ((rowAt a j (w.site 0) t).adjacent (!w.k)) = .absent) :
    Route a j w lo hi := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have sideF : ∀ i, i+1 = w.seam → Ten.nearSide j.M.B (w.site i) w.k (w.site (i+1)) := by
    intro i h
    rw [across base i h]
    change Ten.nearSide j.s.B _ _ _
    unfold Ten.nearSide dir
    cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> constructor <;> omega
  have sideB : ∀ i, i+1 = w.seam → Ten.nearSide j.M.B (w.site (i+1)) (!w.k) (w.site i) := by
    intro i h
    rw [across base i h]
    change Ten.nearSide j.s.B _ _ _
    unfold Ten.nearSide dir
    cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false] <;>
      constructor <;> omega
  have apart : ∀ i, i+1 = w.seam →
      (w.site (i+1) = Ten.shift (w.site i) w.k j.M.B ↔ gap = 0) ∧
      (w.site i = Ten.shift (w.site (i+1)) (!w.k) j.M.B ↔ gap = 0) := by
    intro i h
    rw [across base i h]
    change (_ = Ten.shift _ _ j.s.B ↔ _) ∧ (_ = Ten.shift _ _ j.s.B ↔ _)
    unfold Ten.shift dir
    cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false] <;>
      constructor <;> constructor <;> intro e <;> omega
  refine
    { form := form
      path := ?_
      live := live
      tests := tests
      young := young
      address := address
      member := member
      ahead := ?_
      behind := ?_
      crossed := ?_
      joined := ?_
      quiet := quiet }
  · intro x _ y _ e
    rw [base x,base y] at e
    have d : dir w.k ≠ 0 := by unfold dir; split <;> decide
    have h := mul_left_cancel₀ d (add_left_cancel e)
    have key : ∀ p q : ℕ, p < q →
        (p:ℤ) * (j.s.B:ℤ) + (if p < w.seam then 0 else (gap:ℤ)) <
          (q:ℤ) * (j.s.B:ℤ) + (if q < w.seam then 0 else (gap:ℤ)) := by
      intro p q pq
      have m : ((p:ℤ)+1) * (j.s.B:ℤ) ≤ (q:ℤ) * (j.s.B:ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast pq) b.le
      have gp : (gap:ℤ) < j.s.B := by exact_mod_cast small
      have g0 : (0:ℤ) ≤ gap := by positivity
      split <;> split <;> nlinarith
    rcases lt_trichotomy x y with l|l|l
    · exact absurd h (key x y l).ne
    · exact l
    · exact absurd h.symm (key y x l).ne
  · intro i on t d
    by_cases h : i+1 = w.seam
    · exact (nears a j (live i (by omega) t d) (live (i+1) on t d) (sideF i h) (tests i (by omega) t d)).1
    · have p := live (i+1) on t d
      rw [← fore' base i h] at p
      exact (touches j (live i (by omega) t d) p (tests i (by omega) t d)).2.trans
        (congrArg (j.h · t) (fore' base i h))
  · intro i on t d
    by_cases h : i+1 = w.seam
    · exact (nears a j (live (i+1) on t d) (live i (by omega) t d) (sideB i h) (tests (i+1) on t d)).1
    · have p := live i (by omega) t d
      rw [← back' base i h] at p
      exact (touches j (live (i+1) on t d) p (tests (i+1) on t d)).2.trans
        (congrArg (j.h · t) (back' base i h))
  · intro act two i e t d
    have q := form.bounds
    have sh := form.shape
    rw [ite_eq_left act] at sh
    have on : i+1 < w.n := by have := (stages j.s).1; omega
    rw [touch two i e t d]
    refine ⟨?_,?_⟩
    · rw [nearRow a j (live i (by omega) t d) (live (i+1) on t d) (sideF i e) (tests i (by omega) t d)]
      exact decide_eq_decide.mpr (and_congr (apart i e).1 Iff.rfl)
    · rw [nearRow a j (live (i+1) on t d) (live i (by omega) t d) (sideB i e) (tests (i+1) on t d)]
      exact decide_eq_decide.mpr (and_congr (apart i e).2 eq_comm)
  · intro i on ne t d
    have p' := live i (by omega) t d
    rw [← back' base i ne] at p'
    exact joinedAt a j (live (i+1) on t d) p' (by rw [back' base i ne]; exact (ink i on ne t d).symm) (tests (i+1) on t d)

#print axioms bent
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
