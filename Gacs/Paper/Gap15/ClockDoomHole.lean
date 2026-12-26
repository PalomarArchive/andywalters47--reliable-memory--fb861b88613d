module

public import Gacs.Paper.Gap15.ClockDoomTrace

/-! G · §16.4 → §20.2. The centre must be absent for the remainder of the lookback. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


theorem raw (now : belonging j.A o (Nineteen.place j.s o k) t) :
    (stateRow j.r j.h o t k).addr.val = (k:ℤ) := by
  have h : o+(k:ℤ)*j.s.B-(stateRow j.r j.h o t k).addr.val*j.s.B = o := now.1
  apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by exact_mod_cast (limits j.s).2.1.ne')
  omega

theorem half_in (s : Level) : s.Q/2 < s.Q := by have := (stages s).1;omega

namespace Span
variable (q : Span j o a b)
include q

theorem hole (later : a+j.M.P.upper ≤ t) (last : t ≤ b)
    (dry : j.pitchGuard o a b) : ¬ belonging j.A o (Nineteen.place j.s o (j.s.Q/2)) t := by
  intro filled
  let k := j.s.Q/2
  let y := Nineteen.place j.s o k
  have inside : k < j.s.Q := half_in j.s
  have date : a ≤ t := le_self_add.trans later
  have past : ∀ w ∈ Set.Ico a t, closedRow j o (atTime j.h w) :=
    fun w g => q.holds ⟨g.1,g.2.le.trans last⟩
  have trace := q.traced ⟨date,last⟩ filled past
  have live (w : Time) (g : w ∈ Set.Icc a t) : (atCell j.A ⟨y,w⟩).kind.live := by
    rw [(trace w g).1.2];trivial
  have full : Fourteen.up j.M j.h y t := by
    intro w low high
    exact (j.ground.letters _ (live w ⟨le_of_add_le_add_right (later.trans high),low⟩)).1
  have safe : Fourteen.observed j.M j.h y t := by
    intro w low high
    exact dry k inside w ⟨le_of_add_le_add_right (later.trans high.le),low.trans last⟩
  obtain ⟨v,vt,short,sw⟩ := Fourteen.last_switch j.ground.tests full safe
    (le_add_self.trans later)
  have av := lt_of_add_lt_add_right (later.trans_lt short)
  have change := continuation q.start q.cold (fun w g => past w ⟨g.1,g.2.trans_le vt⟩) av sw
    (dry k inside v ⟨av.le,vt.trans last⟩)
    (fun w g => (trace w ⟨g.1,g.2.le.trans vt⟩).1) (live v ⟨av.le,vt⟩)
  apply change.2.2
  exact (raw change.1).trans (by unfold k center;omega)
end Span
end Doom


end Stage

end
end Gacs.Paper.Frontier
