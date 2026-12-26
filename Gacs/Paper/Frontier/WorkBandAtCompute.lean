module

public import Gacs.Paper.Frontier.WorkBandCaptureBand

/-! §19.5. Read both tracks of every pitch at its own first Compute crossing. Blank padding follows the reader convention. No common instant or exact-codeword premise. -/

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
open Caller.Field Loading Loading.Post
open Live.Parity.Height

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

/-- The actual old bank at Compute. Each address has its own time. -/
def rawAt (o : ℤ) (lo hi : Time) : Ribbon.Ink :=
  fun i => if i < j.s.Q then
    (memory j o i (moment a j o lo hi i j.s.compute)).narrow
  else scanAt a j o lo i

include b

theorem oldDigit (i : ℕ) (d : Bool) :
    rawAt a j o lo hi i (Slot.box Slot.util d) =
      scanAt a j o lo i (Slot.box Slot.util d) := by
  by_cases on : i < j.s.Q
  · rw [rawAt,ite_eq_left on]
    have edge := Recheck.cross a j b on (d:=j.s.compute) le_rfl le_self_add
    obtain ⟨q,early,call,old⟩ := edge.rose
    have under : heightAt j o i q < j.s.compute := Nat.lt_of_succ_le old.le
    have date : q ∈ Set.Icc lo hi := ⟨early.le,call.before.le.trans edge.date.2⟩
    have post : Post.Read j o lo hi i q q (moment a j o lo hi i j.s.compute) :=
      ⟨early.le,call.before,edge.date.2,call,rfl,under⟩
    exact (Post.center a j b on post d).trans
      ((Post.retained a j b on date under d).symm.trans
        (Caller.link a.frame j.n (block j.s j.L j.h o lo) i on _).symm)
  rw [rawAt,ite_eq_right on]

theorem capturedCode (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (rawAt a j o lo hi) =
      Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o u) := by
  refine Eq.trans ?_ (retainedCode a j b date cap)
  funext g k
  unfold Ribbon.wordAt
  split
  · exact oldDigit a j b _ false
  · exact oldDigit a j b _ true

theorem captureAtCompute (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.readBand (a.headerWidth j.n) Slot.util (rawAt a j o lo hi) =
      letter j.r.tracks (block j.s j.L j.h o u) :=
  (Ribbon.shifted (a.headerWidth j.n) (capturedCode a j b date cap)).trans
    (Ribbon.installedReads (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
      (block j.s j.L j.h o u))

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
