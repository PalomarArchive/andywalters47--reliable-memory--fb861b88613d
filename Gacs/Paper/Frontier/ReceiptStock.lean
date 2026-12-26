module

public import Gacs.Paper.Frontier.ReceiptTopology

/-! §18.1. Restart condition for one utility stream. The old transaction is relevant only while still pending with the same center. New scratch and all empty-tag bits are unrestricted. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
variable {d l : Bool} {f : History} {v : Time}

/-- These are exclusively conditions on the low row and its history. -/
structure Stock (j : Stage D δ) (o : ℤ) (lo : Time) (d l : Bool) (f : History) : Prop where
  initial : ∀ ⦃i⦄, i < j.s.Q → carries j.s f d l (memory j o i lo)
  pending : ∀ ⦃i u⦄, i < j.s.Q → u < lo → lo < u + j.A.M.P.upper →
    j.h (point j o i) u = j.h (point j o i) lo → coming j.s f d l (port j o i u)

theorem blank (empty : ∀ i, i < j.s.Q → (memory j o i 0).rack (!d) l .util = none) :
    Stock j o 0 d l f := by
  constructor
  · intro i on z tag
    rw [empty _ on] at tag
    contradiction
  intro _ _ _ impossible
  exact False.elim (not_lt.mpr zero_le impossible)

theorem Stock.first (seed : Stock j o lo d l f) (on : i < j.s.Q)
    (act : Read j o lo hi i w u t) (low : u < lo) : coming j.s f d l (port j o i u) := by
  have before : lo < t := act.start.trans_lt act.before
  exact seed.pending on low (before.trans act.action.short)
    (act.action.held lo low.le before).symm

def resident (j : Stage D δ) (o : ℤ) (i : ℕ) (lo v : Time) (d l : Bool) (f : History) :=
  ∀ ⦃u⦄, u ∈ Set.Icc lo v → carries j.s f d l (memory j o i u)

def places (j : Stage D δ) (o : ℤ) (lo : Time) (l : Bool) (f : History) :=
  l = false → ∀ ⦃i⦄, i < j.s.Q → ∀ z, z < j.s.compute → f i z (data j o i lo Slot.util)

def behind (j : Stage D δ) (o : ℤ) (lo hi v : Time) (d l : Bool) (f : History) (i : ℕ) :=
  ∀ ⦃w u t⦄, Read j o lo hi i w u t → t ≤ v → lo ≤ u → coming j.s f d l (port j o i u)

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l : Bool} {f : History} {v : Time}
include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

