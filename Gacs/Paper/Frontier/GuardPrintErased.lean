module

public import Gacs.Paper.Frontier.GuardPrintTag
public import Gacs.Paper.Frontier.CallerEffectiveOld
public import Gacs.Paper.Frontier.WorkBandActive
public import Gacs.Paper.Frontier.CallerTraceOld
public import Gacs.Paper.Frontier.CallerMoment
public import Gacs.Paper.Frontier.CallerAdvance
public import Gacs.Paper.Frontier.CallerExtract
public import Gacs.Paper.Frontier.CallerClipRail
public import Gacs.Paper.Frontier.CallerColumn
public import Gacs.Paper.Frontier.CallerCapture
public import Gacs.Paper.Uniform.LiveRecoverEmpty
public import Gacs.Paper.Frontier.RecoverFormat

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}

theorem dark (s : Level) (a : Upper.Sizes) (w : LetterRead.HeadWord s a)
    (p : Twenty.Packets s a.packet) (x : Upper.Raw s a) (h : x = LetterRead.raw s a w p)
    (e : w = fun _ => false) : x.2.1 = (LetterRead.fallback s.next).val := by
  rw [h,e,← Ribbon.exactRaw,Ribbon.erased]
theorem offWord (s : Level) (a : Upper.Sizes) (p : Twenty.Packets s 0) :
    LetterRead.raw s (WidthZero.thin a) (fun _ => false) p =
      (false,Control.Natal.print s.next false,fun _ => false) := by
  rw [WidthZero.unique p]
  refine (Ribbon.exactRaw s (WidthZero.thin a) (fun _ => false)
    (WidthZero.empty s)).symm.trans ((Ribbon.erased s (WidthZero.thin a)
      (WidthZero.empty s)).trans ?_)
  exact Prod.ext rfl (Prod.ext rfl (WidthZero.keep_zero s a))

end Field
end
end Gacs.Paper.Frontier.Caller
