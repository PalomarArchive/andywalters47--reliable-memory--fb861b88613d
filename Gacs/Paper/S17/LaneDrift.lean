module

public import Gacs.Paper.S17.LaneCold
public import Gacs.Paper.Gap15.ClearAge
public import Gacs.Paper.S17.MarkCalls

/-! §16.4 → §20.2. Keep the chosen clock away from either age cut while the stale pin clears. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The whole clearance charge is 2814 upper dwells.
This bound includes both partial endpoint intervals. -/
theorem pin_ticks (r : MemberRun j.A x a b)
    (g : PairGrid j.A.h x x a b) (short : b ≤ j.pinTime a Twelve.reach) :
    g.n ≤ 4223 := by
  by_contra total
  have k : 4222+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g r _ k).trans ((g.point k.le).2.1.trans short))
  have pos := j.A.M.P.pos
  have ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower := (limits j.s).2.2.2.2
  change (4222:Time)*j.A.M.P.lower ≤ ((21:ℕ):Time)*tau (128+1) j.A.M.P.upper+((42:ℕ):Time)*tau 1 j.A.M.P.upper at q
  unfold tau at q
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_zero,
    NNReal.coe_ofNat] at ratio q pos
  norm_num at q
  linarith

/-- All individual age changes in the one-column history
are unit modular changes, whether actual calls or clipped holds. -/
theorem pin_step (r : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    {i : ℕ} (k : i < g.n) :
    |offset (j.A.F (j.h x (g.date i))).age (j.A.F (j.h x (g.date (i+1)))).age| ≤ 1 := by
  by_cases change : j.h x (g.date (i+1)) = j.h x (g.date i)
  · rw [change,(offset_zero _ _).mpr rfl]
    decide
  obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g r k change
  have came := r.live _ ⟨(g.point k.le).1,(g.point k.le).2.1⟩
  unfold member at came
  rw [←eq] at came
  have move := j.unit_on (j.physical (atTime j.h w) x _ called.called)
    came (r.live _ ⟨(g.point k).1,(g.point k).2.1⟩)
  change |offset (j.A.F (j.A.h x w)).age
    (j.A.F (j.h x (g.date (i+1)))).age| ≤ 1 at move
  rw [eq] at move
  exact move

/-- One low reading inside the period suffices for the entire
initial clearing interval. It can be read either side of March. -/
theorem pin_age (r : MemberRun j.A x a b) (short : b ≤ j.pinTime a Twelve.reach)
    (lower : 4287 ≤ (j.A.F (j.h x a)).age.val)
    (upper : (j.A.F (j.h x a)).age.val+4223 ≤ j.s.Q) :
    Twelve.reach < (j.A.F (j.h x b)).age.val ∧ (j.A.F (j.h x b)).age.val ≤ j.s.Q := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have ticks := j.pin_ticks r g short
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : 4287 ≤ (age i).val+i ∧ (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero =>
      rw [Nat.add_zero]
      simp [age,g.first,lower]
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have fst : (age 0).val+4223 ≤ j.s.Q := by simpa [age,g.first]
      have lo := ordinary_upper (reverse_amount m)
      have hi := ordinary_upper m
      unfold reverseCut at lo hi
      have h : (age i).val ≠ j.s.U-1 := by unfold Level.U; omega
      have y : (age i).val ≠ 0 := by omega
      exact ⟨by have := lo.resolve_right (fun q => h q.2); omega,
        by have := hi.resolve_right (fun q => y q.1); omega⟩
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  unfold Twelve.reach delta
  omega

end Stage

end
end Gacs.Paper.Frontier
