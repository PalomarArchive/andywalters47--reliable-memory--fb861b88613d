module

public import Gacs.Paper.Gap15.RimWave

/-! §16.4. The same 2,817-dwell thaw charge holds on a full member row with just the local rim clear. -/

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
theorem thawed_rim (dry : j.rimClear o a b) (safe : j.pitchGuard o a b)
    (rows : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t)
    (late : a+2817*j.s.high < v) (hi : v ≤ b)
    (near : j.rim o x) (now : resident j.r j.h o ⟨x,v⟩) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 := by
  let z := v-2814*j.s.high
  rw [show a+2817*j.s.high = a+3*j.s.high+2814*j.s.high by ring] at late
  have eq : z+2814*j.s.high = v := tsub_add_cancel_of_le (le_add_self.trans late.le)
  have start : a+3*j.s.high < z := lt_of_add_lt_add_right (late.trans_eq eq.symm)
  have after : a ≤ z := le_self_add.trans start.le
  have segment : j.pitchGuard o z b :=
    fun k h t g => safe _ h _ ⟨after.trans g.1,g.2⟩
  have outside (y : ℤ) (t : Time) (inside : j.rim o y) (date : t ∈ Set.Icc z v)
      (r : resident j.r j.h o ⟨y,t⟩)
      (out : (headAt j.r j.h ⟨y,t⟩).kind ≠ .member) :
      (headAt j.r j.h ⟨y,t⟩).frozen.val = 0 := by
    exact j.cold_rim dry inside (start.trans_le date.1) (date.2.trans hi) r out
  have off (side : Bool) : ¬shortPin side Twelve.reach (headAt j.r j.h ⟨x,v⟩).frozen :=
    j.rim_pins (a:=z) (b:=v)
      (fun k p t q => segment k p t ⟨q.1,q.2.trans hi⟩)
      (fun t q => rows _ ⟨after.trans q.1,q.2.trans hi⟩) outside
      (by rw [j.pin_cost,eq]) le_rfl near now
  exact Stage.thaw (off false) (off true)


end Stage

end
end Gacs.Paper.Frontier

