module

public import Gacs.Paper.S10.Bottom

/-! First restoration estimate. A held interval [n+1,n+2)
meeting (u−1,u] satisfies n+1 ≤ u < n+3. Thus there are at most
two possible integer rows, even for a nonintegral observation. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (Rectangle region inside covers enters wrong)
open Strong (Near)

def possible (u : ℝ) :=
  ({⌊u⌋₊-1,⌊u⌋₊-2} : Finset ℕ).filter (fun n : ℕ => (n:ℝ)+1 ≤ u ∧ u < n+3)

def strip (c : Point) : Rectangle :=
  ⟨c.1,c.1+1,(window bottomSize c).low,(window bottomSize c).high⟩

variable {c : Point} {n : ℕ} {u : ℝ}

/-- Both integer dates are included, with nonpositive update
dates automatically excluded. -/
theorem mem_possible : n ∈ possible u ↔ (n:ℝ)+1 ≤ u ∧ u < n+3 := by
  rw [possible,Finset.mem_filter,and_iff_right_iff_imp]
  rintro ⟨l,r⟩
  have pos : 0 ≤ u := le_trans (by positivity) l
  have a : n+1 ≤ ⌊u⌋₊ := Nat.le_floor (by push_cast; exact l)
  have b : ⌊u⌋₊ < n+3 := (Nat.floor_lt pos).mpr (by push_cast; exact r)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

/-- Each possible update lies in the positive part of the
test support, on the site in question. -/
theorem possible_inside (h : n ∈ possible (-c.2)) : inside (strip c) n := by
  obtain ⟨l,r⟩ := mem_possible.mp h
  have k : (c.1,(n:Time)+1) ∈ region (window bottomSize c) := by
    rw [region_iff]
    refine ⟨by positivity,?_,?_⟩
    · norm_num [point,spanMargin,bottomSize]; omega
    · simp only [point,around,bottomSize,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
      constructor <;> linarith
  exact ⟨⟨le_rfl,lt_add_one _⟩,k.2⟩

/-- Widening the one-site strip to the full window preserves
the cost of the update. -/
theorem strip_in (c : Point) : region (strip c) ⊆ region (window bottomSize c) := by
  rintro ⟨x,t⟩ ⟨⟨l,r⟩,k⟩
  refine ⟨?_,k⟩
  simp only [strip,window,Set.mem_Ico,bottomSize,Nat.cast_one] at l r ⊢
  omega

variable {Tr : MarkedRule q} {Q : Seven.Wide.Noise (q+1)} {ε : ℝ} {w : Paths (q+1)}

/-- A bottom hit entails an actual incorrect deterministic
field at one of the possible updates of the center site. -/
theorem bad_row (h : hit bottomSize c (marks Tr w)) :
    ∃ n ∈ possible (-c.2), enters (strip c) (wrong Tr) n w := by
  obtain ⟨p,⟨x,t⟩,y,d,rfl,f⟩ := h
  simp only [Restore.slab,bottomSize,point,Nat.cast_one] at x
  have eq : y = c.1 := by omega
  subst y
  simp only [point,run,bottomSize] at t
  unfold mark hold at f
  cases a : ⌊d⌋₊ with
  | zero =>
    rw [a] at f
    exact False.elim (Bool.false_ne_true f)
  | succ n =>
    rw [a] at f
    refine ⟨n,mem_possible.mpr ?_,(row_bad Tr w n _).mp f⟩
    obtain ⟨l,r⟩ := (Nat.floor_eq_iff zero_le).mp a
    have low := NNReal.coe_le_coe.mpr l
    have high := NNReal.coe_lt_coe.mpr r
    push_cast at low high
    constructor <;> linarith [t.1,t.2]

/-- A nearby entrywise table pays 4ε for every bottom
restoration event, including the clipped initial windows. -/
theorem base_restores (h : Seven.Nearby Tr Q ε) (e : 0 ≤ ε) :
    restores Q bottomSize (marks Tr) (ENNReal.ofReal (4*ε)) := by
  intro c
  have each : ∀ n ∈ possible (-c.2),
      covers Q (region (strip c)) {w | enters (strip c) (wrong Tr) n w}
        (ENNReal.ofReal (2*ε)) :=
    fun _ l => Seven.wrong_paid h (possible_inside l)
  have sum := Seven.sum (events := fun n => {w | enters (strip c) (wrong Tr) n w})
    (regions := fun _ => region (strip c)) (cost := fun _ => ENNReal.ofReal (2*ε)) each
  refine Seven.monotone sum ?_ (fun _ hw => bad_row hw) ?_
  · rintro _ ⟨n,_,p⟩
    exact strip_in _ p
  · have k : (possible (-c.2)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
        (by rw [Finset.card_singleton]))
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_left (show ((possible (-c.2)).card:ℝ≥0∞) ≤ 2 by exact_mod_cast k) _).trans
    rw [two_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end
end Gacs.Paper.Ten
