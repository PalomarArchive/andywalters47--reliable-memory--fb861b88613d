module

public import Ports.Site
public import Gacs.Paper.Frontier.RecoverFeeds
public import Gacs.Paper.Uniform.LiveMailMarks

/-! CLAUDE_1, 23 December 2026. §§10.6, 18. The physical route of a neighbour's word, on one undamaged interval. A line
of cells runs through the sending colony and possibly one arm to the far end of the receiving colony. At one place, the
seam, there may be an extra gap of less than one cell. What the cells of such a line read of each other is in `Bridge23`. Nothing is assumed about the program, the
ages, or what happened outside the interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {a b t : Time} {x y o p : ℤ} {i m : ℕ}

theorem live_of_member {z : j.L.S} (h : (j.A.F z).kind = .member) : (j.A.F z).kind.live := by rw [h]; trivial

theorem live_of_eq {z w : j.L.S} (e : z = w) (h : (j.A.F w).kind.live) : (j.A.F z).kind.live := e ▸ h

/-- Place `i` of a line which starts at `o` and runs to side `k`, with an extra gap `r` before the place `seam`. -/
def track (s : Level) (k : Bool) (o : ℤ) (r seam i : ℕ) : ℤ :=
  o + (if k then 1 else -1)*((i:ℤ)*s.B + if seam ≤ i then (r:ℤ) else 0)

theorem track_inj {s : Level} {k : Bool} {r seam l : ℕ} (e : track s k o r seam i = track s k o r seam l) : i = l := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  unfold track at e
  have h : (i:ℤ)*s.B + (if seam ≤ i then (r:ℤ) else 0) = (l:ℤ)*s.B + (if seam ≤ l then (r:ℤ) else 0) := by
    cases k <;> simp only [Bool.false_eq_true,ite_true,ite_false] at e <;> omega
  have mono (u v : ℕ) (uv : u < v) :
      (u:ℤ)*s.B + (if seam ≤ u then (r:ℤ) else 0) < (v:ℤ)*s.B + (if seam ≤ v then (r:ℤ) else 0) := by
    have := mul_lt_mul_of_pos_right (show (u:ℤ) < v by exact_mod_cast uv) pos
    split <;> split <;> omega
  rcases lt_trichotomy i l with q|q|q
  · exact absurd h (mono i l q).ne
  · exact q
  exact absurd h (mono l i q).ne'

theorem track_next {s : Level} {k : Bool} {r seam : ℕ} (small : r < s.B) :
    Ten.nearSide s.B (track s k o r seam i) k (track s k o r seam (i+1)) ∧
    Ten.nearSide s.B (track s k o r seam (i+1)) (!k) (track s k o r seam i) ∧
    (track s k o r seam (i+1) = Ten.shift (track s k o r seam i) k s.B ↔ (i+1 = seam → r = 0)) ∧
    (track s k o r seam i = Ten.shift (track s k o r seam (i+1)) (!k) s.B ↔ (i+1 = seam → r = 0)) := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have e : ((i+1:ℕ):ℤ)*s.B = (i:ℤ)*s.B+s.B := by push_cast; ring
  unfold track Ten.nearSide Ten.shift
  rw [e]
  generalize (i:ℤ)*s.B = z
  cases k <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> split <;> omega

/-- The cells of a line, all occupied and undamaged on one interval. -/
structure Line (j : Stage D δ) (k : Bool) (o : ℤ) (r seam n : ℕ) (a b : Time) : Prop where
  small : r < j.s.B
  live : ∀ i < n, ∀ t ∈ Set.Icc a b, (j.A.F (j.h (track j.s k o r seam i) t)).kind.live
  tests : ∀ i < n, ∀ t ∈ Set.Icc a b, guard j.M j.h (track j.s k o r seam i) t true

/-- The colony at `y` stands on side `k` of the one at `o`, with `n` cells and a gap of `r` between them. -/
def Beside (s : Level) (k : Bool) (o y : ℤ) (n r : ℕ) : Prop :=
  y = o + (if k then 1 else -1)*(((s.Q:ℤ)+n)*s.B + r)

/-- First place of the line that starts in the colony at `o` and leaves it to side `k`. -/
def rear (s : Level) (k : Bool) (o : ℤ) : ℤ := if k then o else o+((s.Q:ℤ)-1)*s.B

theorem track_sender {s : Level} {k : Bool} {r seam : ℕ} (far : s.Q ≤ seam) (on : i < s.Q) :
    track s k (rear s k o) r seam i = Nineteen.place s o (Mail.place s k i).toNat := by
  unfold track rear Mail.place Nineteen.place
  rw [ite_eq_right (not_le.mpr (on.trans_le far))]
  cases k
  · simp only [Bool.false_eq_true,ite_false]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  simp only [ite_true,Int.toNat_natCast]
  ring

theorem track_receiver {s : Level} {k : Bool} {n r seam : ℕ} (beside : Beside s k o p n r) (far : seam ≤ s.Q+n)
    (on : i < s.Q) :
    track s k (rear s k o) r seam (s.Q+n+i) = Nineteen.place s p (Mail.place s k i).toNat := by
  unfold Beside at beside
  subst beside
  unfold track rear Mail.place Nineteen.place
  rw [ite_eq_left (far.trans (Nat.le_add_right _ _))]
  cases k
  · simp only [Bool.false_eq_true,ite_false]
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  simp only [ite_true,Int.toNat_natCast]
  push_cast; ring

/-- An undamaged colony, seen from one place of it. -/
structure Colony (j : Stage D δ) (o : ℤ) (a b : Time) : Prop where
  rows : ∀ t ∈ Set.Icc a b, members j.r j.h o t
  tests : ∀ i < j.s.Q, ∀ t ∈ Set.Icc a b, guard j.M j.h (point j o i) t true

theorem Colony.ofRim (strip : j.RimStrip o a b m) : Colony j o a b :=
  ⟨fun t d => strip.rows t d,strip.safe⟩

theorem mail_on {s : Level} {k : Bool} (on : i < s.Q) :
    (Mail.place s k i).toNat < s.Q ∧ ((Mail.place s k i).toNat : ℤ) = Mail.place s k i := by
  unfold Mail.place
  cases k <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem Colony.cell (c : Colony j o a b) (on : i < j.s.Q) (date : t ∈ Set.Icc a b) :
    member j.A (point j o i) t ∧ ((j.cell (j.h (point j o i) t)).2.core.val.addr.val : ℤ) = i := by
  have band := c.rows t date
  refine ⟨(band.2.2 i on).2,?_⟩
  let h := (stateRow j.r j.h o t i).toHead
  have g : Twelve.legal h := (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.property
  have r := (inner_iff 0 h).mp ((Twelve.placed 0 h g).1 (band.2.2 i on).2)
  have n : Twelve.index h = (i:ℤ) := band.1.2 i on
  exact (Int.emod_eq_of_lt r.1 r.2).symm.trans n

/-- **Two undamaged colonies and the arm between them are one line**, whichever of the two grew the arm: the seam is
at one end of the arm. Both colonies consist of members with known addresses. For `n = 0` there is no arm, and the
colonies touch or stand less than one cell apart. -/
theorem two_colonies {k : Bool} {n r seam : ℕ} (small : r < j.s.B) (left : Colony j o a b) (right : Colony j p a b)
    (beside : Beside j.s k o p n r) (sb : j.s.Q ≤ seam ∧ seam ≤ j.s.Q+n)
    (arm : ∀ i, j.s.Q ≤ i → i < j.s.Q+n → ∀ t ∈ Set.Icc a b,
      (j.A.F (j.h (track j.s k (rear j.s k o) r seam i) t)).kind.live ∧
      guard j.M j.h (track j.s k (rear j.s k o) r seam i) t true) :
    Line j k (rear j.s k o) r seam (2*j.s.Q+n) a b ∧
    ∀ i < 2*j.s.Q+n, (i < j.s.Q ∨ j.s.Q+n ≤ i) → ∀ t ∈ Set.Icc a b,
      member j.A (track j.s k (rear j.s k o) r seam i) t ∧
      ((j.cell (j.h (track j.s k (rear j.s k o) r seam i) t)).2.core.val.addr.val : ℤ) =
        Mail.place j.s k (if i < j.s.Q then (i:ℤ) else (i:ℤ)-(j.s.Q+n)) := by
  have all : ∀ i < 2*j.s.Q+n, (i < j.s.Q ∨ j.s.Q+n ≤ i) → ∀ t ∈ Set.Icc a b,
      member j.A (track j.s k (rear j.s k o) r seam i) t ∧
      ((j.cell (j.h (track j.s k (rear j.s k o) r seam i) t)).2.core.val.addr.val : ℤ) =
        Mail.place j.s k (if i < j.s.Q then (i:ℤ) else (i:ℤ)-(j.s.Q+n)) ∧
      guard j.M j.h (track j.s k (rear j.s k o) r seam i) t true := by
    intro i on side t date
    by_cases s : i < j.s.Q
    · obtain ⟨f,g⟩ := mail_on (k:=k) s
      obtain ⟨u,v⟩ := left.cell f date
      rw [track_sender sb.1 s,ite_eq_left s]
      exact ⟨u,v.trans g,left.tests _ f t date⟩
    obtain ⟨l,rfl⟩ : ∃ l, i = j.s.Q+n+l := ⟨i-(j.s.Q+n),by omega⟩
    have s' : l < j.s.Q := by omega
    obtain ⟨f,g⟩ := mail_on (k:=k) s'
    obtain ⟨u,v⟩ := right.cell f date
    rw [track_receiver beside sb.2 s',ite_eq_right s]
    refine ⟨u,v.trans (g.trans ?_),right.tests _ f t date⟩
    congr 1; push_cast; ring
  have cell : ∀ i < 2*j.s.Q+n, ∀ t ∈ Set.Icc a b,
      (j.A.F (j.h (track j.s k (rear j.s k o) r seam i) t)).kind.live ∧
      guard j.M j.h (track j.s k (rear j.s k o) r seam i) t true := by
    intro i on t date
    by_cases mid : j.s.Q ≤ i ∧ i < j.s.Q+n
    · exact arm i mid.1 mid.2 t date
    have h := all i on (by omega) t date
    exact ⟨live_of_member h.1,h.2.2⟩
  exact ⟨⟨small,fun i on t d => (cell i on t d).1,fun i on t d => (cell i on t d).2⟩,
    fun i on side t d => ⟨(all i on side t d).1,(all i on side t d).2.1⟩⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.two_colonies
