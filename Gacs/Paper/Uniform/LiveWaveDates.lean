module

public import Gacs.Paper.Uniform.LiveSeries

/-! §19.5 dates of the two earlier self-read switches,
the final Initialize switch, and the common interval in
which every column can supply an Interpret step. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Template
noncomputable section

variable (s : Level) (i : ℤ) (r : Fin 3)

def prelude := date s i (origin s r + Eval.unit s) - 2
def startAt := date s i (origin s r + 2*Eval.unit s+1)
def loadAt := startAt s i r - 1
def firstRun := 132*(origin s r + 2*Eval.unit s+2) + 65*s.Q
def paidAt := 132*(origin s r+3*Eval.unit s)
def nextRound := 132*(origin s r+Eval.span s)

theorem horizon : nextRound s r ≤ 132*s.process := by
  have h := (room s r).1
  unfold nextRound
  omega

theorem load_succ : loadAt s i r + 1 = startAt s i r := by
  unfold loadAt startAt date
  omega

theorem overlap (h : 6*s.Q ≤ Eval.unit s) :
    firstRun s r + s.Q ≤ paidAt s r ∧ paidAt s r < nextRound s r := by
  have k := (stages s).1
  unfold firstRun paidAt nextRound
  have q : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  omega

variable (a : inside s i) (h : 6*s.Q ≤ Eval.unit s)
include a h

theorem ordered :
    prelude s i r + 2 + s.Q ≤ loadAt s i r ∧
    startAt s i r ≤ firstRun s r ∧
    startAt s i r < nextRound s r := by
  have k := (stages s).1
  have l := sides s i a
  have g := overlap s r h
  unfold prelude loadAt startAt date firstRun
  unfold firstRun at g
  omega

theorem prior : loadAt s i r < 132*s.process := by
  have u := (ordered s i r a h).2.2
  have l := load_succ s i r
  have e := horizon s r
  omega

omit a h in
theorem initialized : count s i (loadAt s i r) = origin s r + 2*Eval.unit s := by
  unfold count loadAt startAt date
  omega

omit a in
theorem progress {t : ℕ} (l : prelude s i r ≤ t) (u : t < nextRound s r) :
    origin s r ≤ count s i t ∧ count s i t < origin s r + Eval.span s := by
  have k := (stages s).1
  unfold prelude date at l
  unfold nextRound at u
  unfold count
  omega

omit a in
theorem boundary {t : ℕ} (l : t = prelude s i r + 1) :
    offset s i r t < Eval.unit s := by
  have k := (stages s).1
  unfold prelude date at l
  unfold offset count
  omega

omit a h in
theorem ready {t : ℕ} (l : prelude s i r + 2 ≤ t) :
    Eval.unit s ≤ offset s i r t := by
  unfold prelude date at l
  unfold offset count
  omega

omit a h in
theorem started {t : ℕ} (l : startAt s i r ≤ t) :
    2*Eval.unit s < offset s i r t := by
  unfold startAt date at l
  unfold offset count
  omega

omit h in
theorem moving {t : ℕ} (l : firstRun s r ≤ t) (u : t < paidAt s r) :
    2*Eval.unit s + 1 < offset s i r t ∧ offset s i r t < 3*Eval.unit s := by
  have d := sides s i a
  have k := (stages s).1
  unfold firstRun at l
  unfold paidAt at u
  unfold offset count
  omega

omit a h in
theorem linked {t : ℕ} (j : ℤ) (d : i-1 ≤ j ∧ j ≤ i+1)
    (e : 2*Eval.unit s + 1 < offset s i r t) : startAt s j r ≤ t := by
  have g := near s i d
  unfold offset count at e
  unfold startAt date
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

