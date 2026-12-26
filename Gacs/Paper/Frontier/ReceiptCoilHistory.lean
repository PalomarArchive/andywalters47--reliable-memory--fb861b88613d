module

public import Gacs.Paper.Frontier.ReceiptCoilKnown

/-! §18.1. All simultaneous physical switches preserve the provenance of newer mobile letters, including unchanged stamps with a rewritten bit. -/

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

variable {v z T : Time} {s : Time → Sheet}
local notation "D" => (r.L:ℤ)
local notation "A" => busy j.A
local notation "F" => Channel.tap a j r f
local notation "base" => Sheet.rate (s z) (q-1)
local notation "kept" => Channel.Covers a j r f z T
local notation "hitAt" => Traced a j r f s z T
variable (path : Channel.Route a j r f lo hi) (price : Price a j r f lo hi)
  (entry : Entry a j r f lo hi) (wire : f = .util → Channel.Connected a j r lo hi)
  (road : Relay (busy j.A) r.site (Channel.tap a j r f) lo hi r.L (r.q j.s) s)
  (date : lo+j.s.high ≤ z) (free : Channel.row a j r f z (r.q j.s-1)=none) (last : T ≤ hi)
include path price entry wire road date free last

omit path price entry wire free in
theorem tracedStill (first : z ≤ v) (low : v ≤ t) (high : t ≤ T)
    (on : inside D q i) (quiet : ∀ u, v < u → u ≤ t → ¬ switch j.h (cells i) u)
    (prior : hitAt v i) : hitAt t i := by
  have start := (le_self_add.trans date).trans first
  have endAt := high.trans last
  have active := road.run _ on.1 (by have := on.2;omega)
  have same (x : Time) (l : v ≤ x) (h : x ≤ t) : j.h (cells i) x = j.h (cells i) v := by
    by_contra changed
    obtain ⟨b,after,short,found⟩ :=
      Thirteen.change_between active.ground.regular.right l changed
    exact quiet _ after (short.trans h) found
  have eq := (road.log.moves _ _ start low endAt).still
    (road.log.data _ ⟨start,low.trans endAt⟩) on
    (fun _ l right => congrArg (Channel.tap a j r f i) (same _ l right)) low
  have hold := same _ low le_rfl
  have priorMark : L t i = L v i := congrArg (Channel.tap a j r f i) hold
  intro p now mobile current
  rw [hold]
  exact prior p (priorMark.symm.trans now) mobile (eq.2.symm.le.trans current)

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
