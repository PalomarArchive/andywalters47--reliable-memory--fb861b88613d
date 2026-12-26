module

public import Gacs.Paper.Frontier.WorkBandMoments
public import Gacs.Paper.Frontier.RecoverPort
public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptHome

/-! §19.5. Neither the information band nor the parity band in the home slot changes between the low boundary and the actual capture. The raw damaged words can be compared without successful correction. -/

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

def scanAt (o : ℤ) (t : Time) := Ribbon.bands a.frame j.n (block j.s j.L j.h o t)

/-- The bands hold the shown word up to its color. -/
theorem bankPaints (o : ℤ) (t : Time) : j.paints (content j.r.tracks (block j.s j.L j.h o t))
    (Ribbon.readBand (a.headerWidth j.n) Slot.util (scanAt a j o t)) :=
  ⟨j.r.tracks.hue (block j.s j.L j.h o t),congrArg (Upper.stain (j.r.tracks.hue (block j.s j.L j.h o t)))
    (Ribbon.installedReads (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n) (block j.s j.L j.h o t)).symm⟩

theorem paintsAt {o : ℤ} {t : Time} {w : j.U.S} (h : w = content j.r.tracks (block j.s j.L j.h o t)) :
    j.paints w (Ribbon.readBand (a.headerWidth j.n) Slot.util (scanAt a j o t)) := h ▸ bankPaints a j o t
include b

theorem retainedDigit (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u)
    (i : ℕ) (d : Bool) :
    scanAt a j o lo i (Slot.box Slot.util d) = scanAt a j o u i (Slot.box Slot.util d) := by
  by_cases on : i < (a.frame.lev j.n).Q
  · exact (Caller.link a.frame j.n (block j.s j.L j.h o lo) i on _).trans
      ((Post.retained a j b on date (Caller.young a j cap on) d).trans
        (Caller.link a.frame j.n (block j.s j.L j.h o u) i on _).symm)
  simp only [scanAt,Ribbon.bands,Ribbon.sites,dite_eq_right on]

theorem retainedCode (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o lo) =
      Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o u) := by
  funext g k
  unfold Ribbon.wordAt
  split
  · exact retainedDigit a j b date cap _ false
  · exact retainedDigit a j b date cap _ true

theorem centerCorrect (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.readBand (a.headerWidth j.n) Slot.util (scanAt a j o lo) =
      letter j.r.tracks (block j.s j.L j.h o u) :=
  (Ribbon.shifted (a.headerWidth j.n) (retainedCode a j b date cap)).trans
    (Ribbon.installedReads (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
      (block j.s j.L j.h o u))

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
