module

public import Gacs.Paper.S13.Maintenance

/-! Algorithm 13.2, p. 125. One damaged end cell suffices.
No hypothesis on the sequence of age tests. The only
writes under study are Watch-depth and Loc-maintain. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

abbrev BitRow := ℕ → Track Bool

def near (i : ℕ) (j : Bool) := if j then i+1 else i-1
def link (N i : ℕ) (j : Bool) := if j then i+1 < N else 0 < i

def blank (N : ℕ) : BitRow :=
  fun i => ⟨false,fun j => count (if j then N-i else i+1)⟩

def hit (N : ℕ) : BitRow :=
  fun i => if i = 0 then ⟨true,fun _ => count 1⟩ else blank N i

def wrong (N : ℕ) (x : BitRow) :=
  (∀ i, i < N → (x i).field = decide (i = 0)) ∧
    (∀ j, ((x 0).seen j).val < healSpan) ∧
    ((x 1).seen false).val < healSpan ∧ ((x (N-1)).seen true).val < healSpan

variable {N : ℕ} (a : 3 ≤ N)

/-- The error differs from the constant block with
correct counters only at position zero. It satisfies
the three boundary bounds used by the induction. -/
theorem one_hit (a : 3 ≤ N) :
    (∀ i, i ≠ 0 → hit N i = blank N i) ∧ wrong N (hit N) := by
  constructor
  · intro i h; simp only [hit,ite_eq_right h]
  refine ⟨?_,?_,?_,?_⟩
  · intro i _
    by_cases h : i = 0 <;> simp [hit,blank,h]
  · intro j; simp [hit,count,healSpan,delta]
  · simp [hit,blank,count,healSpan,delta]
  · simp [hit,blank,count,healSpan,delta,show N-1 ≠ 0 by omega]; omega

def literalRound (N : ℕ) (r : ℕ → Prop) (x : BitRow) : BitRow :=
  fun i => printed (x i) (x ∘ near i) (link N i) (r i)

/-- With the three boundary inequalities no site can
copy the wrong bit or correct the wrong bit. The next
observation preserves all three inequalities. -/
theorem one_kept (a : 3 ≤ N) {x : BitRow} (w : wrong N x) (r : ℕ → Prop) :
    wrong N (literalRound N r x) := by
  obtain ⟨h,b,c,d⟩ := w
  have u : (x 0).field = true := h 0 (by omega)
  have v : (x 1).field = false := h 1 (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro i t
    simp only [literalRound,printed,Function.comp_apply]
    split
    · rename_i g
      have m := g.2.1
      have e : i ≠ 0 := by rintro rfl; exact (b _).ne m
      have f : i ≠ 1 := by rintro rfl; exact c.ne m
      simp only [near,Bool.false_eq_true,ite_false,h _ (by omega : i-1 < N)]
      simp [show i-1 ≠ 0 by omega,e]
    · split
      · rename_i g
        have m := g.2.1
        have e : i ≠ 0 := by rintro rfl; exact (b _).ne m
        have f : i ≠ N-1 := by rintro rfl; exact d.ne m
        simp [near,h _ (by omega : i+1 < N),e]
      · exact h _ t
  · intro j
    cases j <;> simp [literalRound,printed,watchField,watch,link,near,u,v,count,healSpan,delta]
  · simp [literalRound,printed,watchField,watch,link,near,u,v,count,healSpan,delta]
  · simp [literalRound,printed,watchField,watch,link,
      show ¬N-1+1 < N by omega,count,healSpan,delta]

def literalRun (N : ℕ) (r : ℕ → ℕ → Prop) : ℕ → BitRow
  | 0 => hit N
  | n+1 => literalRound N (r n) (literalRun N r n)

/-- For any number of simultaneous rounds, at any
readiness dates, the left end retains its wrong bit
and every other bit stays correct. -/
theorem one_persists (a : 3 ≤ N) (r : ℕ → ℕ → Prop) (n i : ℕ) (l : i < N) :
    (literalRun N r n i).field = decide (i = 0) := by
  have z : wrong N (literalRun N r n) := by
    induction n with
    | zero => exact (one_hit a).2
    | succ m ih => exact one_kept a ih (r m)
  exact z.1 _ l

end
end Gacs.Paper.Thirteen
