module

public import Gacs.Paper.Frontier.Wait

/-! G → F. The two traces required to feed §20, including ongoing work periods. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

/-- A physical endpoint of the §16 waiting trace. The endpoint
is still at a colony address and winds at most once. The last
lag and the accumulated exception allowance remain explicit. -/
structure Waiting (r : Reader s L U) (h : History ℤ L.S) (u v : Time) where
  last : Event
  turns : ℕ
  cap : ℕ
  linger : v ≤ last.t + (2*s.Q:Time)*s.high
  trace : Delay r h u last turns cap
  home : 0 ≤ (headAt r h last).addr.val ∧ (headAt r h last).addr.val < s.Q
  wind : turns = 0 ∨ turns = 1 ∧ (headAt r h last).age.val ≤ 2*s.Q
  price : 2*cap ≤ s.plan.R*s.Q

/-- Translate the running trace into the high bound, deriving
the radius and unwrapped span from its terminal record. -/
theorem Waiting.slow (w : Waiting r h u v) : Nonempty (Slow r h u v) := by
  obtain ⟨m,d,e⟩ := w.trace.route
  refine ⟨⟨w.last,w.turns,m,w.linger,e,?_,?_,by have := w.price; omega⟩⟩
  · unfold age
    rcases w.wind with b|⟨b,f⟩
    · rw [b,zero_mul]
      have := (headAt r h w.last).age.isLt
      omega
    rw [b,one_mul]
    omega
  have := w.home
  unfold radius center
  omega

/-- These are the two distinct cuts the §20 consumer requires.
The first ends in an actual switch. The second may end while
the old value is still displayed, even before any switch. -/
theorem clock (g : Fourteen.passed M h)
    (closed : ∀ x a u v, guarded r h x a false → paired r h x a u v →
        Nonempty (Cycle r h c M u v))
    (pending : ∀ x y a u v, wideWatch r h x y a u v → u ≤ v →
      (∀ t, u ≤ t → t ≤ v → decoded r h y t = decoded r h y u) →
        Nonempty (Waiting r h u v)) : Clock r h c M where
  through x a u v p k l := (closed x a u v p k).elim
    (fun z => Twenty.lower_period r h c M l (Cycle.fast g z))
  ongoing x y a u v p k l := (pending x y a u v p k l).elim
    (fun w => w.slow.elim (upper_margin r h))

end
end Gacs.Paper.Frontier
