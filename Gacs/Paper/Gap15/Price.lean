module

public import Gacs.Paper.Gap15.ClearClock
public import Gacs.Paper.Gap15.Payer

/-! G, §§15.12, 15.16. Any fresh grant whose load was erased consumes an interval on its own genealogy. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}
variable {x : ℤ} {u v t : Time} {m i : ℕ} {d : Protocol p}
namespace Boundary

variable {q : ℕ}

namespace Observations.Grant

/-- A complete active lifetime is an occupied, tested
interval for all of its subsequent physical switches. -/
theorem run (c : Grant b x t u v) : Occupation A x v t := by
  refine ⟨c.ground,c.start,c.now,?_,fun z l s₀ => arm_self A.M (c.guards z l s₀)⟩
  intro i f
  have a : (atCell A ⟨x,i⟩).kind.live := by rw [(c.life _ f).2]; trivial
  exact (c.ground.letters _ a).1

/-- The initial grant itself loads the timer. If its debit
has changed by the time of observation, the lifetime has
already consumed an entire assignment delay in lower dwells. -/
theorem price (c : Grant b x t u v) (d : Protocol p)
    (clock : ClearClock p q) (low : A.M.P.lower = s.low) :
    loadAt p ⟨x,t⟩ = loadAt p ⟨x,v⟩ ∨ v+(q:Time)*s.low ≤ t := by
  have k := (c.life _ ⟨le_rfl,c.now⟩).2
  have born := clock.birth _ _ c.came.1 (c.came.issued k d.heal).1 k
  have live (a : Time) (e : a ∈ Set.Icc v t) : (A.F (A.h x a)).kind.live := by
    have eq : (A.F (A.h x a)).kind = .member := (c.life _ e).2
    rw [eq]; trivial
  have y := c.run.retention (k := q) (fun z => (p.repair z).healing)
    (fun z => (clock.wait z).val) (by rw [born]; exact le_rfl)
    (fun _ e _ f j => clock.step j (live _ e) (live _ f))
  rw [low] at y
  exact y.imp (congrArg Fin.val) id

end Observations.Grant
end Boundary

end
end Gacs.Paper.Gap15
