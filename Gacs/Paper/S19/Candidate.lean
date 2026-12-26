module

public import Gacs.Paper.S19.Mark

/-! Consumer F, Definition 19.5. A
candidate is a switch in an unmarked
strip ending at a full member colony.
A split-work cohort retains its previous
word through the charged Finish wave.
One period is still required for capture. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer}

structure Reader (s : Level) (L A : Layer) where
  state : L.S → Cell s
  tracks : Tracks s L.S A

variable (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

def place (s : Level) (x : ℤ) (i : ℕ) := x+i*(s.B:ℤ)

def block (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (a : Time) : Block L.S s.Q :=
  fun i => h (place s x i) a

def stateRow (t : Time) (i : ℕ) := r.state (h (place s x i) t)

/-- Full membership keeps an existing word visible through a
split. The neighboring ages must still satisfy the complete
ordinary-or-straddle test of Definition 13.6. -/
def cohort (t : Time) :=
  Thirteen.full (stateRow r h x t) ∧
    ∀ i < s.Q, L.L.present (h (place s x i) t) ∧ (stateRow r h x t i).kind = .member

def members (t : Time) :=
  Thirteen.full (stateRow r h x t) ∧ onePeriod true (stateRow r h x t) s.Q ∧
    ∀ i < s.Q, L.L.present (h (place s x i) t) ∧ (stateRow r h x t i).kind = .member

theorem members.cohort {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (e : members r h x t) : Nineteen.cohort r h x t := ⟨e.1,e.2.2⟩

/-- Wide test from §16.1, also the literal inspection area in §19.5. -/
def tested (s : Level) (x y : ℤ) :=
  10*x-(10*(s.Q:ℤ)+11)*s.B ≤ 10*y ∧ 10*y < 10*x+(20*(s.Q:ℤ)+11)*s.B

/-- Retain the printed lookback. Inspect all and only the sites
paid in W₀, so defects outside the direct guard cannot expire an
otherwise continually observed colony. -/
def unhurt (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (v : Time) :=
  ∀ y ∈ Ten.I s.next.B x false, ∀ t, t ≤ v+3*s.high →
    v < t+Fifteen.splitT Fifteen.paidIsland s.high → h y t ∉ L.L.bad

/-- The wider §16.1 inspection still supplies the revised check. -/
theorem direct_in_tested {y : ℤ} (e : y ∈ Ten.I s.next.B x false) :
    tested s x y := by
  rw [Ten.in_I,(limits s).1,Nat.cast_mul] at e
  simp only [Bool.false_eq_true,ite_false] at e
  unfold tested
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  have b : (0:ℤ) ≤ s.B := by positivity
  have h : (0:ℤ) ≤ (s.Q:ℤ)*s.B := by positivity
  omega

def candidate (v : Time) :=
  (∃ i < s.Q, switch h (place s x i) v) ∧ unhurt s L h x v ∧ cohort r h x v

def lookback (s : Level) := 2*s.Q*upper s.plan.R s.n

def choices (t : ℕ) :=
  (Finset.range (t+1)).filter fun j =>
    t < j+lookback s ∧ candidate r h x j

def last (v t : Time) :=
  v ≤ t ∧ t < v+lookback s ∧ candidate r h x v ∧
  ∀ u, v < u → u ≤ t → ¬candidate r h x u

/-- The finite candidate test is exact
on every held interval, including the
cutoff where an older switch expires. -/
theorem in_choices {j : ℕ} {t : Time} :
    j ∈ choices r h x ⌊t⌋₊ ↔
      (j:Time) ≤ t ∧ t < j+lookback s ∧ candidate r h x j := by
  rw [choices,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff zero_le,Nat.floor_lt zero_le,Nat.cast_add]

/-- Every actual candidate comes from
an integer switch of a lower member. -/
theorem grid_candidate (d : discrete h) {v : Time} (k : candidate r h x v) :
    ∃ j : ℕ, v = j := by
  obtain ⟨i,_,p⟩ := k.1
  exact switches_integer d p

/-- The maximal grid choice is the
latest qualifying switch of the real
history, provided there is a choice. -/
theorem latest (d : discrete h) (t : Time) (k : (choices r h x ⌊t⌋₊).Nonempty) :
    last r h x ((choices r h x ⌊t⌋₊).max' k) t := by
  obtain ⟨l,g,p⟩ := (in_choices r h x (t := t)).mp (Finset.max'_mem _ k)
  refine ⟨l,g,p,?_⟩
  intro u a b e
  obtain ⟨j,rfl⟩ := grid_candidate r h x d e
  have c := (in_choices r h x (t := t)).mpr ⟨b,g.trans (add_lt_add_left a _),e⟩
  exact a.not_ge (Nat.cast_le.mpr (Finset.le_max' _ j c))

end
end Gacs.Paper.Nineteen
