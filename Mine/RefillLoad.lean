module

public import Mine.LoadLadder
public import Gacs.Paper.S17.FreshLoad

/-! The load ladder on the physical history. The refills of one hole are listed by date.
Each reads its parent's load shortly before: the parent is an old member with load 0, or an
earlier refill still in the same life. If no pitch has been refilled twice, every refilled member
keeps load at most the number of pitches of the hole, for as long as that life lasts. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen (Scene Ground atCell)
open Gap15 (Fields ClearClock loadAt)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {f : Gap15.Fields A} {q : ℕ}

/-- The refills of a hole up to a date before which no refilled member was lost. -/
structure Refills (f : Gap15.Fields A) (hole : Finset ℤ) (N : ℕ) (site : ℕ → ℤ)
    (date : ℕ → Time) : Prop where
  inside : ∀ n < N, site n ∈ hole
  once : ∀ m < N, ∀ n < N, site m = site n → m = n
  parent : ∀ n < N, ∃ y u, loadAt f ⟨site n,date n⟩ = loadAt f ⟨y,u⟩+1 ∧
    (loadAt f ⟨y,u⟩ = 0 ∨ ∃ m < n, y = site m ∧ MemberRun A y (date m) u)

theorem Refills.birth {hole : Finset ℤ} {N : ℕ} {site : ℕ → ℤ} {date : ℕ → Time}
    (h : Refills f hole N site date) (c : ClearClock f q) :
    ∀ n < N, loadAt f ⟨site n,date n⟩ ≤ hole.card :=
  Frontier.Ladder.load_le_width (load:=fun n => loadAt f ⟨site n,date n⟩) hole site
    h.inside h.once (by
      intro n l
      obtain ⟨y,u,eq,old|⟨m,lt,rfl,run⟩⟩ := h.parent n l
      · left
        omega
      right
      refine ⟨m,lt,?_⟩
      have := run.falls c
      change loadAt f _ ≤ loadAt f _ + 1
      omega)

/-- No refilled member reaches the fatal load during its first life. -/
theorem Refills.safe {hole : Finset ℤ} {N : ℕ} {site : ℕ → ℤ} {date : ℕ → Time} {t : Time}
    {n : ℕ} (h : Refills f hole N site date) (c : ClearClock f q)
    (narrow : hole.card < healSpan) (l : n < N) (run : MemberRun A (site n) (date n) t) :
    (f.repair (A.h (site n) t)).healing.val < healSpan :=
  ((run.falls c).trans (h.birth c n l)).trans_lt narrow

end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.Refills.safe
