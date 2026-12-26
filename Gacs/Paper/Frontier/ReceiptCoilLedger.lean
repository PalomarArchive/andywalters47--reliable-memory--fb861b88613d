module

public import Gacs.Paper.Frontier.ReceiptCoilAppend

/-! §18.1. A physical switch on the extension has a real earlier observation and retains both adjacent permissions. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {v z : Time} {s : Time → Sheet} {b₀ : Sheet}
local notation "D" => (r.L:ℤ)

def Promise {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi v : Time)
    (m : ℤ → Mark) :=
  ∀ i, inside r.L (r.q j.s) i → ∀ u t, lo ≤ u → u ≤ v → v < t → t ≤ hi →
      PhysicalRead j.A (r.site i) u t →
      Writes r.L (r.q j.s) i m (update r.L (r.q j.s) i (m i) (Channel.row a j r f t i))

def Ledger {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi v : Time) :=
  ∃ s, Log r.L (r.q j.s) (Channel.row a j r f) s lo v ∧ Promise a j r f lo hi v (s v).mark

theorem noChange (start : v ≤ u) (last : u ≤ t)
    (between : ∀ w, v < w → w < t → ¬switch j.h (cells i) w)
    (real : L u i ≠ L v i) : switch j.h (cells i) u ∧ u=t := by
  have hit : j.h (cells i) u ≠ j.h (cells i) v :=
    fun eq => real (congrArg (tap a j r f i) eq)
  obtain ⟨w,after,prior,changed,_,_⟩ := firstExit (x:=cells i)
    (P:=fun z => z = j.h (cells i) v) j.ground.regular.right j.ground.regular.finite
    start rfl hit
  have eq := (prior.trans last).eq_or_lt.resolve_right (fun e => between w after e changed)
  have old : w = u := prior.antisymm (last.trans_eq eq.symm)
  exact ⟨old ▸ changed,old.symm.trans eq⟩

theorem actual (on : inside D q i) : sites i := ⟨on.1,by have := on.2;omega⟩

variable (path : Channel.Route a j r f lo hi) (price : Price a j r f lo hi)
  (ok : ∀ t ∈ Set.Icc lo hi, Valid a j r f t)
include path price ok

omit path price in
theorem betweenReady (start : lo ≤ v) (last : t ≤ hi)
    (between : ∀ i, inside D q i → ∀ w, v < w → w < t → ¬switch j.h (cells i) w)
    (current : Ready D q (L v) b₀) (after : v ≤ u) (early : u < t) :
    Ready D q (L u) b₀ := by
  have kind := (ok u ⟨start.trans after,early.le.trans last⟩).range
  refine ⟨⟨current.chart.row,?_,kind.scope,kind.lower,current.chart.size,current.chart.start⟩,current.seq⟩
  intro i on
  rw [current.chart.exactAt _ on]
  exact Eq.symm (of_not_not (fun changed => early.ne
    (noChange after early.le (between i on) changed).2))

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
