module

public import Gacs.Paper.S14.Serve

/-! Correct time for the first step on p.132, using
Create on every visible unblocked update. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

def quota (b : Bool) (c : Counter p₀) :=
  if b then 0 else if c.val = 0 then p₀+1 else c.val

/-- An arbitrarily corrupted countdown starts
at most p₀+1 calls from an active request. -/
theorem initial_cost (b : Bool) (c : Counter p₀) : quota b c ≤ p₀+1 := by
  have := c.isLt
  unfold quota; split_ifs <;> omega

/-- The request is on exactly when no further
service is required. -/
theorem raised (b : Bool) (c : Counter p₀) : quota b c = 0 ↔ b = true := by
  by_cases f : b = true
  · simp [quota,f]
  refine iff_of_false ?_ f
  unfold quota
  rw [ite_eq_right f]
  by_cases h : c.val = 0
  · rw [ite_eq_left h]; exact Nat.succ_ne_zero _
  · rw [ite_eq_right h]; exact h

/-- A missing neighbor gives one tick of progress,
or the flag is already up and remains up. -/
theorem creating (b : Bool) (c : Counter p₀) :
    let z := createFlag false b c
    quota z.1 z.2 = 0 ∨ quota z.1 z.2 < quota b c := by
  by_cases h : b = true
  · left; simp [quota,createFlag,h]
  have f : b = false := Bool.eq_false_iff.mpr h
  simp only [createFlag,waitStep,f,Bool.false_eq_true,ite_false,Bool.not_true,
    Bool.false_or,decide_eq_true_eq]
  by_cases a : c.val = 0
  · simp [quota,a,loaded,p₀]
  by_cases l : c.val = 1
  · simp [quota,l]
  have k : c.val-1 ≠ 0 := by omega
  simp [quota,a,l,k]
  change 0 < c.val; omega

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a t : Time} (F : S → Actor s) (j : Bool)

def req (z : S) := quota ((F z).creating j) ((F z).createWait j)
def issues (M : Rob S D) :=
  ∀ w x z, Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) z →
    let y := create (view M.L F M.B w x)
    (F z).creating j = y.creating j ∧ (F z).createWait j = y.createWait j

/-- A vacant target prevents its potential
creator from seeing adjacency. -/
theorem no_link {w : Config ℤ S}
    (a : ¬M.L.present (w (Ten.shift x j M.B))) :
    (view M.L F M.B w x).adjacent j = false :=
  Bool.eq_false_iff.mpr fun b => a (location M.L F b).2.1.1

/-- If the target is continuously empty and the
creator executes 14.5 on every update, its flag must
be up after 24 upper periods, allowing a corrupted
countdown and an initial partial dwell. -/
theorem asserted (run : IntervalChecks M h x a t) (rule : issues F j M)
    (v : ∀ b, a ≤ b → b ≤ t → ¬M.L.present (h (Ten.shift x j M.B) b))
    (time : a+24*M.P.upper ≤ t) :
    (F (h x t)).creating j = true := by
  have g : acts M h x a t (req F j) := by
    intro b z l k w
    obtain ⟨i,e⟩ := rule _ _ _ w
    have f := no_link (x := x) (w := atTime h b) (M := M) F j (v _ l k)
    simp only [req,i,e,create,f]
    exact creating _ _
  rw [← raised _ ((F (h x t)).createWait j)]
  exact ready run (fun z => initial_cost ((F z).creating j) ((F z).createWait j)) g
    (by norm_num [tau,p₀]; exact time)

end
end Gacs.Paper.Fourteen
