module

public import Gacs.Paper.Gap15.CyclePanel

/-! §19.5–7 → §17.2. An unconditional first Compute interval and a precise recurrent vote condition for the actual encoded transition. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn.Powered

open Twelve Thirteen Frontier Gacs.Paper.Uniform Uniform.Template
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level} {a : Upper.Sizes} {t : ℕ} {b : Bool} {x : ℤ}

variable {α : Type} [Fintype α] [Nonempty α] (g : Eval.Adjunct α)
    (c : Boot.Suffix) (h : Boot.Higher) (b : Bool)
    (u : ℤ → Word (Upper.aux s a)) (coins : ℕ → ℤ → Bool)

/-- The initialized word line. The first input bits are the
ones at time zero. Every later bit is that of the new state. -/
def line (t : ℕ) : Line s a :=
  run (agent g c h) (start b u (coins 0)) (fun i => coins (i+1)) t

/-- All paid calls through any number of periods. The
hypothesis tests three physical kind bits per Vote at just
one specified time per site in each period. It says nothing
about membership, repair, clocks or the decision latch. -/
theorem through
    (paid : ∀ i < t, ∀ x k, i+1 = arrival s.next (seat s.next x) k →
      Present (panel α (line (s:=s) (a:=a) g c h b u coins i) x)) :
    Sound b (line (s:=s) (a:=a) g c h b u coins t) t := by
  induction t with
  | zero => exact initial b u (coins 0)
  | succ i ih =>
    exact (ih (fun l il => paid l (by omega))).proceed g c h (coins (i+1)) (paid i (by omega))

/-- No correctness assumption about any received word or
computed vote is needed up to the very first Process call.
All tape fields can start arbitrarily. The symbols at that
instant are the actual output of the compiled program. -/
theorem before_process (before : t ≤ 132 * s.next.process) :
    rowAt b (controls (line (s:=s) (a:=a) g c h b u coins t)) t := by
  cases t with
  | zero => exact (initial (s:=s) (a:=a) b u (coins 0)).clock
  | succ i =>
    have o : Sound b (line (s:=s) (a:=a) g c h b u coins i) i := by
      apply through
      intro q l x k e
      unfold arrival at e
      omega
    exact o.next_row (agent g c h) (coins (i+1))

/-- A sufficient condition for every colony to keep its links
at every synchronous date, with the literal program running.
The remaining premise is about the actual panel contents. -/
theorem linked
    (paid : ∀ i x k, i+1 = arrival s.next (seat s.next x) k →
      Present (panel α (line (s:=s) (a:=a) g c h b u coins i) x))
    (t : ℕ) (p : ℤ) (root : seat s.next p = 0) :
    Thirteen.full (fun k => (line (s:=s) (a:=a) g c h b u coins t (p+(k:ℕ))).2.1.core.val) :=
  (through (s:=s) (a:=a) g c h b u coins (t:=t) (fun i _ => paid i)).clock.full root

end
end Gacs.Paper.Seventeen.Turn.Powered
