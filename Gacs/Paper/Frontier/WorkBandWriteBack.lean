module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandFullTally
public import Gacs.Paper.Frontier.WorkBandWidthBack

/-! §19.11 → §20.2. The computed and voted strip specifies every bit of the exact upper deterministic transition. The last bit is its physical draw, whose distribution is a separate obligation. -/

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


namespace Finish
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots Live.Systematic
variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

theorem joinDraw {n : ℕ} (f : ℕ → Bool) (rest : Fin n → Bool)
    (paid : ∀ i : Fin n, f i.val = Fin.append rest (fun _ : Fin 1 => false) (Fin.castAdd 1 i)) :
    (fun i : Fin (n+1) => f i.val) = Fin.append rest (fun _ : Fin 1 => f n) := by
  funext i
  refine Fin.addCases (m:=n) (n:=1) (fun k => ?_) (fun k => ?_) i
  · have ready := paid k
    rw [Fin.append_left] at ready
    rw [Fin.append_left]
    exact ready
  rw [Fin.append_right]
  fin_cases k
  rfl

include b
theorem complete (data : Two j o lo hi x) (clean : j.proper x) :
    front j.s (captured a j o lo hi) =
      Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (toss a j o lo hi,j.U.Tr x) := by
  let out := j.U.Tr x
  let rest := Fin.append (Binary.code out.1)
    (((Ribbon.Solo j.s).bus j.s).utilityOfAux out.2)
  refine joinDraw (n:=Desk.stem Access.fixed j.s) (captured a j o lo hi) rest ?_
  intro k
  exact (elected a j b data k).trans (congrFun (forecast a j clean) (Fin.castAdd 1 k))

end Finish

end
end Gacs.Paper.Frontier.WorkBand
