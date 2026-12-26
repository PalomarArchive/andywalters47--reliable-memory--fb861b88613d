module

public import Gacs.Paper.S17.OlderRow

/-! G → 19.5. Price every repair path between two actual nearby decoder stamps. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Upper bound on crossed pitches during two QH plus two H. -/
def edgeWidth (s : Level) := s.Q/100000000+healSpan
def runTime (s : Level) : Time := (2*(s.Q:Time)+2)*s.high

/-- The actual short window is contained in the paid local search. -/
theorem short_span (s : Level) : runTime s ≤ reachSpan s := by
  apply mul_le_mul_of_nonneg_right _ zero_le
  have q := (stages s).1
  exact_mod_cast (show 2*s.Q+2 ≤ 10000000*s.Q by omega)

/-- The first arm of 43 steps is free. Any additional travel must
pay the actual release delay in lower, rather than upper, dwells. -/
theorem short_moves (cost : (m:Time)*(growDelay*s.low) ≤ runTime s) :
    m ≤ s.Q/100000000 := by
  have ratio := (limits s).2.2.2.2
  have bound : 2*m*growDelay ≤ (2*s.Q+2)*3 := by
    apply (Nat.cast_le (α:=Time)).mp
    apply le_of_mul_le_mul_right _ (limits s).2.2.1
    push_cast
    calc
      _ = 2*((m:Time)*(growDelay*s.low)) := by ring
      _ ≤ 2*runTime s := mul_le_mul_of_nonneg_left cost zero_le
      _ = (2*(s.Q:Time)+2)*(2*s.high) := by unfold runTime; ring
      _ ≤ (2*(s.Q:Time)+2)*(3*s.low) := mul_le_mul_of_nonneg_left ratio zero_le
      _ = _ := by ring
  rw [show growDelay = 423150816 by decide] at bound
  have q := (stages s).1
  omega

/-- Thus a later stamp cannot lie deeper in an older body
than its true paid distance to the first unblocked cell. -/
theorem outside (law : Protocol p) (clk : ClearClock p Gap15.Boundary.clearDelay)
    (orders : germOrders A) (scan : ∀ y, 25*|y-x| ≤ (s.next.B:ℤ) → Column A y a b)
    (mem : belonging A o x b) (late : a+A.M.P.upper < v) (old : v ≤ b)
    (elapsed : b ≤ a+runTime s) :
    ∃ y, |y-x| ≤ (edgeWidth s:ℤ)*s.B ∧ ¬barrier A o y v := by
  have duration := elapsed.trans (add_le_add_right (short_span s) _)
  obtain ⟨k,_⟩ := rooted law clk orders scan mem
    (le_self_add.trans (late.le.trans old)) duration
  obtain ⟨y,dist,free⟩ := k.reaches law scan (k.inside duration) late old
  have steps := short_moves (le_of_add_le_add_left (k.expenditure.1.trans elapsed))
  have fit : k.length ≤ edgeWidth s := by
    have a₀ := k.lengthPaid
    have a₁ := load_bound p ⟨x,b⟩
    unfold edgeWidth
    omega
  exact ⟨y,dist.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast fit) (by positivity)),free⟩

end
end Gacs.Paper.Seventeen.Locus
