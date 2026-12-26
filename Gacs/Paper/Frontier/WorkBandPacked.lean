module

public import Gacs.Paper.Frontier.WorkBandBank

/-! §§18–19. Lift the packed memory equation to every real non-Finish switch. No common clock, port alignment, initial clearance or subsequent survival premise. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

open Caller Caller.Field
open scoped Control

def packed (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  ∃ aux adv same panel, Caller.bank P n y = Store.load (P.lev n) panel
    (Store.store (P.lev n) (issueWith Live.Recover.Receiver.program (P.lev n)
      ⟨.guarded,305,aux⟩ (Caller.Field.portsAt P n q) false adv same).mail)

theorem ground (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) :
    packed P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  let still := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.addr.val = raw.center.2.core.val.addr.val)
  have ready : Live.Caller.copiedNow P.low m = false := by
    erw [Tower.cell,oldTag step] at open'
    exact Live.Caller.no cfg P.jobs.codec m (Or.inl open')
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have result : b = (issueWith Live.Recover.Receiver.program P.low ⟨.guarded,305,cfg.upperUtility⟩
      (Caller.Field.portsAt P 0 i) false act still).mail := by
    rw [Caller.Field.portsAt,same,← codec]
    change (Live.switchWith P.jobs.codec cfg m).effect.mail = _
    rw [Live.Caller.reply,ready]
  refine ⟨cfg.upperUtility,act,still,b.votes.localBits,?_⟩
  rw [baseMemory step]
  exact congrArg (fun x => Store.load P.low b.votes.localBits (Store.store P.low x)) result

theorem upstairs (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (open' : (P.cell (n+1) i.center).2.core.val.age.val ≠ (P.lev (n+1)).U-1)
    (shape : Shape m (Caller.upper P n i)) :
    packed P (n+1) i z := by
  let x := (Caller.upper P n i).blur
  let cfg := p.cfg x.s
  obtain ⟨r,w⟩ := installedAt same step occupied shape
  refine ⟨cfg.upperUtility,adv x,Access.same x,r,w.trans ?_⟩
  have ready : Access.cut x = false := decide_eq_false (fun q => open' q.1.1)
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  rw [Caller.Field.portsAt,config,← codec]
  exact congrArg (fun e : Effect => Store.load x.s r (Store.store x.s e.mail))
    ((Access.reply p x).trans (by rw [ready];rfl))

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem memoryStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    packed a.frame n i z := by
  cases n with
  | zero => exact ground rfl rfl rfl act open'
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact upstairs (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)

end Loading

end
end Gacs.Paper.Frontier.WorkBand
