module

public import Gacs.Paper.Gap15.RimStrip

/-! §16.4. A pivot crossing cannot fall within the initial thaw margin, even when the outer arms are disturbed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace RimStrip
variable {j : Stage p e} (r₀ : j.RimStrip o a b k)
include r₀
theorem reached (date : a+j.s.high ≤ b)
    (start : j.openAge o k (a+j.s.high))
    (high : ¬j.belowAt o k b) :
    a + (lead j.s:Time)*j.s.high ≤ b := by
  have on := Nat.lt_of_succ_lt r₀.inside.2
  let x := Nineteen.place j.s o k
  have run : MemberRun j.A x (a+j.s.high) b :=
    ⟨j.ground,date,fun v h => ((r₀.rows v ⟨le_self_add.trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => r₀.safe _ on _ ⟨le_self_add.trans h.1,h.2⟩⟩
  by_contra! short
  have drift := j.body_drift (n:=lead j.s) run
    (short.le.trans (add_le_add_left le_self_add _))
    (fun _ h => (r₀.before_cut on h.1 h.2).2)
  change (stateRow j.r j.h o b k).age.val ≤
    (stateRow j.r j.h o (a+j.s.high) k).age.val + 2*lead j.s+2 at drift
  have q := (stages j.s).1
  unfold lead at drift
  unfold belowAt at high
  unfold openAge at start
  omega

end RimStrip

end Stage

end
end Gacs.Paper.Frontier

