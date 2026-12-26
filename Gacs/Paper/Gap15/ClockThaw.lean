module

public import Gacs.Paper.Gap15.ClockPinOrigin

/-! G · §16.4 → §20.2. Any remaining frozen time in a complete ordinary row is close to the initial cut or to an actual activation. No initial cleanliness of signs, heights or thaw timers is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

theorem pin_cost (a : Time) :
    j.pinTime a Twelve.reach = a+2814*j.s.high := by
  change a+(((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) = _
  unfold tau
  norm_num
  ring

theorem thaw_except (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (rows : ∀ t ∈ Set.Icc a b, members j.r j.h o t)
    (late : a+2817*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩)
    (quiet : ∀ m u, a ≤ u → u ≤ v → j.arose o m u → u+2815*j.s.high ≤ v) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 := by
  let z := v-2814*j.s.high
  rw [show a+2817*j.s.high = a+3*j.s.high+2814*j.s.high by ring] at late
  have eq : z+2814*j.s.high = v := tsub_add_cancel_of_le (le_add_self.trans late.le)
  have start : a+3*j.s.high < z := lt_of_add_lt_add_right (late.trans_eq eq.symm)
  have after : a ≤ z := le_self_add.trans start.le
  have segment : j.pitchGuard o z b :=
    fun k h t g => safe _ h _ ⟨after.trans g.1,g.2⟩
  have outside (y : ℤ) (t : Time) (date : t ∈ Set.Icc z v)
      (r : resident j.r j.h o ⟨y,t⟩)
      (out : (headAt j.r j.h ⟨y,t⟩).kind ≠ .member) :
      (headAt j.r j.h ⟨y,t⟩).frozen.val = 0 := by
    by_contra fail
    obtain ⟨u,au,ut,l,m,born⟩ := j.arm_pin dry (start.trans_le date.1) (date.2.trans hi) r out fail
    have lag := quiet m u au (ut.trans date.2) born
    have bound : u+j.s.high+2814*j.s.high ≤ z+2814*j.s.high := by
      rw [eq,show u+j.s.high+2814*j.s.high = u+2815*j.s.high by ring]
      exact lag
    exact l.not_ge ((le_of_add_le_add_right bound).trans date.1)
  have off (side : Bool) : ¬shortPin side Twelve.reach (headAt j.r j.h ⟨x,v⟩).frozen :=
    j.row_pins (a:=z) (b:=v)
      (fun k p t q => segment k p t ⟨q.1,q.2.trans hi⟩)
      (fun t q => (rows _ ⟨after.trans q.1,q.2.trans hi⟩).cohort) outside
      (by rw [j.pin_cost,eq]) le_rfl now
  exact Stage.thaw (off false) (off true)

end Stage

end
end Gacs.Paper.Frontier
