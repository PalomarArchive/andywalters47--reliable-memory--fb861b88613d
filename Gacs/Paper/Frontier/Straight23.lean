module

public import Gacs.Paper.Frontier.Road23
public import Gacs.Paper.Frontier.Touch23

/-! §18. Building a route. Cells that stand one width apart in a line, occupied, tested and
not yet in Process, with the addresses and roles of a travel line, are a route: what each
reads ahead and behind, and that neighbours touch, follow from where they stand. This covers
two colonies that touch, two colonies joined by an arm on the same grid, and a colony with
no sender behind it (where the missing neighbour is the one thing still asked). -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

section steps
variable {a j} {w : Way} {first : ℤ}
    (base : ∀ i, w.site i = first + dir w.k * ((i:ℤ) * (j.s.B:ℤ)))
include base

theorem fore (i : ℕ) : Gap15.near j.A (w.site i) w.k = w.site (i+1) := by
  rw [base i,base (i+1)]
  unfold Gap15.near Ten.shift dir
  rw [show j.A.M.B = j.s.B from rfl]
  cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> push_cast <;> ring

theorem back (i : ℕ) : Gap15.near j.A (w.site (i+1)) (!w.k) = w.site i := by
  rw [base i,base (i+1)]
  unfold Gap15.near Ten.shift dir
  rw [show j.A.M.B = j.s.B from rfl]
  cases w.k <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false] <;>
    push_cast <;> ring
end steps

/-- §18. A straight line of cells one width apart is a route. -/
theorem straight (w : Way) {lo hi : Time} (first : ℤ) (form : w.Shape j.s)
    (touch : w.n = 2*j.s.Q → w.touch = true)
    (base : ∀ i, w.site i = first + dir w.k * ((i:ℤ) * (j.s.B:ℤ)))
    (live : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, (j.A.F (j.h (w.site i) t)).kind.live)
    (tests : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, guard j.M j.h (w.site i) t true)
    (young : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, ageAt j (w.site i) t < j.s.process)
    (address : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
      ((j.cell (j.h (w.site i) t)).2.core.val.addr.val:ℤ) = Mail.place j.s w.k (w.loc j.s i))
    (member : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
      ((j.cell (j.h (w.site i) t)).2.kind = .member ↔
        (w.active = true ∧ i < j.s.Q) ∨ w.n-j.s.Q ≤ i))
    (ink : ∀ i, i+1 < w.n → ∀ t ∈ Set.Icc lo hi,
      (j.A.F (j.h (w.site i) t)).color = (j.A.F (j.h (w.site (i+1)) t)).color)
    (quiet : w.active = false → ∀ t ∈ Set.Icc lo hi,
      edge j.s (rowAt a j (w.site 0) t).center.here ((rowAt a j (w.site 0) t).side (!w.k)).here
        (!w.k) ((rowAt a j (w.site 0) t).adjacent (!w.k)) = .absent) :
    Route a j w lo hi where
  form := form
  path := by
    intro x _ y _ e
    rw [base x,base y] at e
    have b : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have d : dir w.k ≠ 0 := by unfold dir; split <;> decide
    have h := mul_left_cancel₀ d (add_left_cancel e)
    exact_mod_cast mul_right_cancel₀ b.ne' h
  live := live
  tests := tests
  young := young
  address := address
  member := member
  ahead := fun i on t d => by
    have p := live (i+1) on t d
    rw [← fore base i] at p
    exact (touches j (live i (by omega) t d) p (tests i (by omega) t d)).2.trans
      (congrArg (j.h · t) (fore base i))
  behind := fun i on t d => by
    have p := live i (by omega) t d
    rw [← back base i] at p
    exact (touches j (live (i+1) on t d) p (tests (i+1) on t d)).2.trans
      (congrArg (j.h · t) (back base i))
  crossed := fun act two i e t d => by
    have fl := Way.flat form
    have q := form.bounds
    have sh := form.shape
    rw [ite_eq_left act] at sh
    have on : i+1 < w.n := by have := (stages j.s).1; omega
    have p := live (i+1) on t d
    have h := ink i on t d
    rw [← fore base i] at p h
    have p' := live i (by omega) t d
    have h' := (ink i on t d).symm
    rw [← back base i] at p' h'
    rw [touch two]
    refine ⟨joinedAt a j (live i (by omega) t d) p ?_ (tests i (by omega) t d),
      joinedAt a j (live (i+1) on t d) p' ?_ (tests (i+1) on t d)⟩
    · exact h
    · rw [back base i]; exact (ink i on t d).symm
  joined := fun i on _ t d => by
    have p' := live i (by omega) t d
    rw [← back base i] at p'
    exact joinedAt a j (live (i+1) on t d) p' (by rw [back base i]; exact (ink i on t d).symm) (tests (i+1) on t d)
  quiet := quiet

#print axioms straight
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
