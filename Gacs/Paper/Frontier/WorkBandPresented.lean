module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandMachine

/-! §§18–19. Interpret one observed mail pair. Both source registers may differ from canonical codewords. A masked terminal may carry any raw adjacency bit. The comparison fixes every visible port. -/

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

def presented (o : ℤ) (lo hi u : Time) (m : Twenty.Receipt j.s j.L.S) :=
  ∀ d, Ribbon.handed (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
    m (block j.s j.L j.h o u) (fun _ => rawAt a j o lo hi) (pinsAt a j o lo hi) d

include b

theorem asPanel (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    bareMachine a j o lo hi =
      Ribbon.panel (p:=a.frame) (n:=j.n) (a.headerWidth j.n)
        (block j.s j.L j.h o u) (fun _ => rawAt a j o lo hi) (pinsAt a j o lo hi) := by
  have eq := Ribbon.shifted (a.headerWidth j.n) (capturedCode a j b date cap)
  exact congrArg (fun z => Ten.Input.mk z (bareMachine a j o lo hi).side
    (bareMachine a j o lo hi).adjacent) eq

theorem preservesPorts (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u)
    (old : (content j.r.tracks (block j.s j.L j.h o u)).2.1.kind ≠ .vac)
    (m : Twenty.Receipt j.s j.L.S) (h : presented a j o lo hi u m) :
    j.sees (atMachine a j o lo hi) =
    j.sees (Upper.dress (j.hueOf (content j.r.tracks (block j.s j.L j.h o u)))
      (Twenty.answer j.r (content j.r.tracks (block j.s j.L j.h o u)) m)) := by
  have old' : (letter j.r.tracks (block j.s j.L j.h o u)).2.1.kind ≠ .vac := (content_kind a j).symm ▸ old
  have paint := content_dye a j old'
  have ink : j.hueOf (content j.r.tracks (block j.s j.L j.h o u)) = rowHue j o lo :=
    (congrArg j.hueOf paint).trans ((b.passage 0).rowHue_eq (ink_on a j) date)
  rw [ink]
  refine j.sees_dress _ ?_ fun d => ?_
  · refine (congrArg (Upper.dye (rowHue j o lo)) (bareHome a j b date cap)).trans ?_
    exact (congrArg (Upper.dye (rowHue j o lo)) paint).symm
  rw [asPanel a j b date cap]
  exact Ribbon.sameSides (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
      m (block j.s j.L j.h o u) (fun _ => rawAt a j o lo hi) (pinsAt a j o lo hi) h d

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
