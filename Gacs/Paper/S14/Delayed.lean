module

public import Gacs.Paper.S14.Pace

/-! Algorithms 14.8–10 against the immediate
latent-to-germ instruction on p.134. Consecutive
invocation convention of #4055. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (j g : Bool)

/-- No fresh delayed invocation can write at once.
This holds independently of the age and the offer. -/
theorem fresh_wait (u : Input (Actor s)) :
    (passiveOrder u j g (loaded p₃)).1 = .none := by
  rw [called]
  have n : (loaded p₃).val ≠ 1 := by decide
  simp [n]

/-- If a latent letter never lasts two consecutive
views, from a reset timer no Grow.passive action is
ever performed. This is conditional on the strict
reading of "immediately" when the timer is waiting. -/
theorem transient (u : ℕ → Input (Actor s)) (w : ℕ → Counter p₃)
    (init : w 0 = loaded p₃)
    (clock : ∀ n, w (n+1) = (passiveOrder (u n) j g (w n)).2)
    (quick : ∀ n, (u n).center.kind = .latent → (u (n+1)).center.kind ≠ .latent)
    (n : ℕ) : (passiveOrder (u n) j g (w n)).1 = .none := by
  cases n with
  | zero => rw [init]; exact fresh_wait _ _ _
  | succ n =>
    by_cases l : passive (u n) j g
    · have f : ¬passive (u (n+1)) j g := fun z => quick _ l.1.1 z.1.1
      rw [stopped_growth _ _ _ f]
    · rw [clock,stopped_growth _ _ _ l]
      exact fresh_wait _ _ _

/-- The stored depth gate also fails after the
first arm's own update at its initial outer address.
The next target is tested in direction opposite j. -/
theorem second_gate (u v : Input (Actor s))
    (a : u.center.addr.val = endAddr s j + sign j)
    (updated : (v.side (!j)).depth (!j) = probe u (!j)) :
    ¬nonGermLess v (!j) := by
  intro l
  have b := l.2.1
  rw [updated,seen_pair] at b
  exact b.2 (new_boundary _ _ a)

/-- Even an attacker capable of passing all of a
calling rule's tests cannot order the death of a
live adjacent cell after its own observed Create
reset, as long as that reset is current. -/
theorem after_reset (u v : Input (Actor s)) (a : u.adjacent (!j))
    (issued : (v.side j).creating (!j) = (create u).creating (!j)) :
    adapt v j = .none := by
  have z := issued.trans (stop_request u a)
  simp [adapt,permit,Fourteen.issue,z]

end
end Gacs.Paper.Fourteen
