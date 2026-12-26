module

public import Gacs.Paper.Uniform.LiveService

/-! I and J → §19.5. Supply the exact input strip of the
self interpreter from a finite clean service history. The
row is the low register of the actual old utility, observed
only up to the last local service deadline. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m)
abbrev spare := Boot.spare Access.Local v.spare
abbrev extraStore (m : ℕ) := Eval.localTracks Uniform.device (extra m)

namespace Service
variable {v} {z : Sample} {A : ℕ} (w : Service v z A)

theorem start (j : Job v z) (i : ℤ) (a : Uniform.closed (length (machine v) z A) i) :
    Eval.prepared Uniform.device (feeder (m := m)) (extraStore m) (spare v)
      (Eval.input (machine v) z A) (length (machine v) z A) w.table (w.boot i) i := by
  obtain ⟨s,h,b,u,c⟩ := w.init i a
  refine ⟨h,b,?_,?_⟩
  · have e := s.load j A
    rw [u] at e
    exact e
  change tape (read (w.row (min 0 w.last) i)) = _
  rw [Nat.zero_min,c]
  rfl

theorem update (t : ℕ) (i : ℤ) (x : Sample)
    (h : Uniform.closed (length (machine v) z A) i) (e : w.event t i = some x) :
    Eval.aligned Uniform.device (feeder (m := m)) (extraStore m) (spare v)
      w.table x t i := by
  unfold event at e
  split at e
  next q =>
    obtain ⟨l,b⟩ := q
    cases Option.some.inj e
    obtain ⟨a,d,c,k⟩ := w.fast t l i h b
    refine ⟨a,d,?_,?_,?_⟩
    · rw [table,min_eq_left l,c]
      rfl
    · rw [table,min_eq_left l.le]
      rfl
    intro r
    obtain ⟨j,u⟩ := k r
    exact ⟨(congrArg tape j).trans (by rw [table,min_eq_left l.le]),
      (congrArg tape u).trans (by rw [table,min_eq_left l.le])⟩
  contradiction

def screen (j : Job v z) :
    Eval.session z (extra m) (feeder (m := m)) (spare v) A w.table w.last where
  boot := w.boot
  events := w.event
  dates := w.date
  load := w.start j
  hold := w.idle
  read := w.update
  limit := w.endAt
  progress _ _ := w.mono (Nat.le_succ _)
  paid := w.operation

end Service
end
end Gacs.Paper.Uniform.Live.Desk

