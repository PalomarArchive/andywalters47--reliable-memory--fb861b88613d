module

public import Gacs.Paper.Uniform.LiveBooted

/-! §19.5. Asynchronous starts of the guarded strip on the
65/132 wave. Read the first post-reset field in advance at
each silent site. No active switch sees a pre-reset neighbor,
so this resampling changes no observed marching input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Trace
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3) {i : ℤ} {t : ℕ} (b : Funded v z) (a : inside z.bottom i)

def sampled (t : ℕ) (i : ℤ) := w.row (max (startAt z.bottom i r) t) i
def fired (s : Level) (r : Fin 3) (t : ℕ) (i : ℤ) := decide (startAt s i r ≤ t)

theorem idle (h : fired z.bottom r t i = false) :
    w.sampled r (t+1) i = w.sampled r t i := by
  have j := of_decide_eq_false h
  rw [sampled,sampled,max_eq_left (by omega),max_eq_left (by omega)]

theorem startedAt (f : fired z.bottom r t i = true) :
    w.sampled r t i = w.row t i := by
  rw [sampled,max_eq_right (of_decide_eq_true f)]

include b a

theorem pastTick (f : fired z.bottom r t i = true) (h : t < nextRound z.bottom r) :
    Eval.active (w.row t i) ∧ Eval.tick (w.row t i) = offset z.bottom i r t := by
  have u := (ordered _ _ r a b.quarter.1).1
  have k := load_succ z.bottom i r
  have y := of_decide_eq_true f
  exact w.early_tick b r a t (by omega) h

theorem coupled (f : fired z.bottom r t i = true) (h : t < nextRound z.bottom r)
    (on : Eval.running (w.row t i).blur) :
    coupling (w.row t i) (w.sampled r t) i := by
  have u := (w.pastTick r b a f h).2
  have n : 2*Eval.unit (w.row t i).s + 1 < Eval.tick (w.row t i) := on.2.1
  rw [u,w.level _ _ a] at n
  unfold coupling
  rw [sampled,sampled,max_eq_right (linked _ _ _ (i-1) (by omega) n),
    max_eq_right (linked _ _ _ (i+1) (by omega) n)]
  exact w.sides t (h.trans_le (horizon _ _)) i a

theorem step (f : fired z.bottom r t i = true) (h : t < nextRound z.bottom r) :
    Eval.Proper Uniform.device (Eval.Buffer Tips) (w.sampled r t i) ∧
    ¬Eval.reset (w.sampled r t i).blur ∧
    read (w.sampled r (t+1) i) = field (machine v) (w.sampled r t i) ∧
    (Eval.running (w.sampled r t i).blur → coupling (w.sampled r t i) (w.sampled r t) i) := by
  have l := of_decide_eq_true f
  have q := h.trans_le (horizon _ _)
  rw [w.startedAt r f,w.startedAt r (show fired z.bottom r (t+1) i = true from
    decide_eq_true (by omega))]
  refine ⟨w.proper q a,?_,w.fieldAt q a,w.coupled r b a f h⟩
  intro e
  have v : Eval.tick (w.row t i) = 2*Eval.unit (w.row t i).s := e.2
  rw [(w.pastTick r b a f h).2,w.level _ _ a] at v
  exact (Wave.started _ _ _ l).ne v.symm

theorem busy (l : firstRun z.bottom r ≤ t) (h : t < paidAt z.bottom r) :
    fired z.bottom r t i = true ∧ Eval.running (w.sampled r t i).blur := by
  have f : fired z.bottom r t i = true :=
    decide_eq_true ((ordered _ _ r a b.quarter.1).2.1.trans l)
  have u := h.trans (overlap _ _ b.quarter.1).2
  rw [w.startedAt r f]
  obtain ⟨g,d⟩ := w.pastTick r b a f u
  refine ⟨f,g,?_⟩
  change 2*Eval.unit (w.row t i).s+1 < Eval.tick (w.row t i) ∧
    Eval.tick (w.row t i) < 3*Eval.unit (w.row t i).s
  rw [w.level _ _ a,d]
  exact moving _ _ _ a l h

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Trace

