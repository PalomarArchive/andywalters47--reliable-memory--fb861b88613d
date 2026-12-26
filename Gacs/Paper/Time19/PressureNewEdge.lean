module

public import Gacs.Paper.Time19.PressureBidLocks

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {j m : Address e.j.s}

theorem followsCount.noNew (d : followsCount e c k u i b) (seed : Seeded)
    (ok : Ordered e c b) (before : u ≤ t) (dt : t ≤ b)
    (old : stands e c j u) (new : stands e c m t) (fresh : ¬stands e c m u)
    (pos : m.val = j.val+sign r) : False := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → u ≤ v → v ≤ t → stands e c m v →
      False from this _ t rfl before le_rfl new
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date uv vt live
    have prior := ok.before (vt.trans dt)
    obtain ⟨q,older,qv,price,present,act,hist⟩ := historyStep seed prior live
    rcases previousKind act present live.on with prev|born
    · have was : stands e c m q := hist.stood live ⟨prev,
        (congrArg Subtype.val (captured act prev live.on).1).symm.trans live.addr⟩
      rcases le_total q u with low|early
      · exact (fresh (prior.clear.stay seed prior.cap was low uv)).elim
      exact ih _ (older.trans_eq date) q rfl early (qv.le.trans vt) was
    have close := orderingOutside seed prior uv d.1.mid d.1.read.1 old live fresh pos
    obtain ⟨z,s,h,st,_,bid⟩ := birthOffer seed prior live act born hist (live.offAt close)
    obtain ⟨rfl,eq⟩ := close.forced h
    subst s
    exact d.tooSoon seed ok old st (uv.trans price.le) (qv.le.trans (vt.trans dt)) bid

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
