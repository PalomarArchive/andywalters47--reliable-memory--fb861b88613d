module

public import Gacs.Paper.Frontier.CallerStay
public import Gacs.Paper.Frontier.CallerPeers

/-! §§9,11,19.11. On the actual pre-Finish transition at any floor the scalar output is the common literal applied to the true member ports. No external interpreter or port-value hypothesis. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open scoped Control
open Live.Parity
namespace Field

theorem atHigher (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (open' : (P.cell (n+1) i.center).2.core.val.age.val ≠ (P.lev (n+1)).U-1)
    (shape : Shape m (upper P n i)) :
    feeds P (n+1) i z := by
  let x := (upper P n i).blur
  let cfg := p.cfg x.s
  have f := registered same step occupied shape
  refine ⟨cfg.upperUtility,adv x,looks (input x),⟨rfl,rfl⟩,upperSide P i,?_⟩
  have ready : Access.cut x = false := decide_eq_false (fun q => open' q.1.1)
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  intro k l
  rw [f.narrow k l,config,← codec]
  change (p.call x).effect.mail.narrow _ = _
  rw [Access.reply,ready]
  rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem marked {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    feeds a.frame n i z := by
  cases n with
  | zero => exact atBase rfl rfl rfl act open'
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact atHigher (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)

open Fifteen
def readAt (x : ℤ) (t : Time) := Ten.neighborhood j.M.L j.M.B (atTime j.h t) x

theorem fromLine {x : ℤ} {t w : Time} (call : PhysicalRead j.A x t w)
    (kept : (j.cell (j.h x w)).2.kind = .member)
    (open' : Stage.Ballot.ageAt j x t < j.s.U-1) :
    feeds a.frame j.n (readAt a j x t) (j.h x w) :=
  marked (n:=j.n) a call.called (show (j.cell (j.h x w)).2.kind.live by rw [kept];decide) open'.ne

end Field

end
end Gacs.Paper.Frontier.Caller

