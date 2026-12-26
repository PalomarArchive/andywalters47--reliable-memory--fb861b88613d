module

public import Gacs.Paper.Frontier.WorkBandCheckFixed

/-! §19.5. Tapping every address at its own first crossing preserves an untouched two-rail word. In particular all three real decodes of one pass read the same source, even when clocks differ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Serving.Deck j o lo hi pivot (Legal.enter j.s))

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

section
variable {l first last α β : ℕ} (deck : Serving.Deck j o lo hi pivot α)
    (obs : Serving.Bounded j o lo hi c α β)
include deck obs

theorem wordHeld (small : l < 30)
    (left : α ≤ first) (right : last ≤ β) (order : first ≤ last)
    (stable : ∀ i < j.s.Q, ∀ lane, Serving.fixed j o lo hi i first last
      (Serving.pin j (Slot.box l lane))) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) l (Serving.snap j o c last) =
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) l (Serving.snap j o c first) := by
  apply Post.packed (s:=j.s) a.scale
  intro i lane used
  have site := Post.fits a.scale used
  have inside : Pulse.own (Slot.box l lane) := Or.inl (railLow small lane)
  simp only [Serving.snap,ite_eq_left inside]
  exact Serving.unaltered deck obs site left right order (stable i site lane)

end
variable (obs : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)))
include b obs

theorem inputSame (h : Fin 6) (v : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (bank h) (Serving.snap j o c (readAge j.s h v)) =
    Ribbon.readBand (a.headerWidth j.n) (bank h) (Serving.snap j o c (cycleAt j.s h)) := by
  have l : cycleAt j.s h ≤ readAge j.s h v := by simp only [readAge,startRead];omega
  have up : readAge j.s h v ≤ writeAge j.s h v :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (passBounds a j h v).2)
  have high : readAge j.s h v ≤ ballot j.s h :=
    up.trans ((Nat.le_add_right _ _).trans (lastCheck j.s h v))
  have limit := high.trans (show ballot j.s h ≤ leave j.s h from by rw [spanEnd];omega)
  have guard : enter j.s ≤ cycleAt j.s h := Nat.le_add_right _ _
  have endAt := (between a j h v).2.2.2
  apply Ribbon.shifted
  exact wordHeld a j b obs (bank_small h) guard
    (up.trans ((Nat.le_add_right _ _).trans endAt)) l fun _ site lane =>
      sourceFixed a j b h lane site (Systematic.source_limits _).1 (Systematic.source_limits _).2
        (fun _ => high) limit

theorem checkValue (h : Fin 6) (v : Fin 3) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) (Slot.check v.val)
      (Serving.snap j o c (stored j.s h v)) =
    Ribbon.canonical a.scale (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (cycleAt j.s h))) := by
  rw [writtenCheck a j b obs h v,inputSame a j b obs h v]

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

