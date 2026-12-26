module

public import Gacs.Paper.S17.TipDirection

/-! §17.2. In an open interval no correction can restore the previous age cycle. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- The only other writers are March and Finish. Both obey the
ordinary upward bound, even across a reset. -/
theorem flank_age {s : Level} {w : Ten.Input (Control.S s)} {z : Control.D s}
    (l : w.center.2.kind = .member) (m : z.kind = .member)
    (idle : ¬Seventeen.moves (Control.pulseRead w) w.center.2.depth)
    (h : Control.Follows w z) :
    z.repair.age.val ≤ w.center.2.repair.age.val+1 := by
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    change z.repair.age.val ≤ (Control.cells w).center.age.val+1
    rw [age,Control.ageOut]
    split
    · rw [Control.rephase,ite_eq_right idle]
      omega
    rw [Control.movement,Control.marchStep_eq]
    have a := march_amount (Control.cells w) w.center.2.marchWait
    dsimp only at a
    change (march (Control.cells w) w.center.2.marchWait).1.age.val ≤ _
    omega
  rw [e] at age
  have z₀ : z.repair.age.val = 0 := congrArg Fin.val age
  rw [z₀]
  omega


/-- Even allowing an initial partially elapsed commitment,
fewer than 160000 calls fit the whole paid service interval. -/
theorem flank_calls {n : ℕ} (limit : t ≤ a+100010*j.M.P.upper)
    (bill : a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower) :
    n < 160000 := by
  by_contra! large
  have rate : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have charge := mul_le_mul_of_nonneg_right
    (show (160000:Time) ≤ n by exact_mod_cast large)
    (zero_le : 0 ≤ j.M.P.lower)
  have pos := j.M.P.pos
  rw [←NNReal.coe_lt_coe] at pos
  rw [←NNReal.coe_le_coe] at rate limit charge bill
  push_cast at pos rate limit charge bill
  linarith only [pos,rate,limit,charge,bill]

end Stage

end
end Gacs.Paper.Frontier
