module

public import Gacs.Paper.Frontier.WorkBandPacked

/-! §§18–19. Extend WorkBandPacked.memoryStep to a crossing into a continuing member. Keep the actual writer flag, including a true one. This supplies the raw mail stamp during the lookback across Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Template.Eval
open Stage
open Caller Caller.Field
variable {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open scoped Control

def seamMemory (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  Caller.Field.coupled (P.lev n) (Caller.Field.portsAt P n q) (P.cell n q.center).2 (Caller.bank P n q.center) ∧
  ∃ aux crossing adv same panel, Caller.bank P n y = Store.load (P.lev n) panel
    (Store.store (P.lev n) (issueWith Live.Recover.Receiver.program (P.lev n)
      ⟨.guarded,305,aux⟩ (Caller.Field.portsAt P n q) crossing adv same).mail)

theorem onGround (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    seamMemory P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  let still := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.addr.val = raw.center.2.core.val.addr.val)
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have result : b = (issueWith Live.Recover.Receiver.program P.low ⟨.guarded,305,cfg.upperUtility⟩
      (Caller.Field.portsAt P 0 i) (Live.Caller.copiedNow P.low m) act still).mail := by
    rw [Caller.Field.portsAt,same,← codec]
    change (Live.switchWith P.jobs.codec cfg m).effect.mail = _
    rw [Live.Caller.reply]
  refine ⟨?_,cfg.upperUtility,Live.Caller.copiedNow P.low m,act,still,b.votes.localBits,?_⟩
  · erw [Caller.bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  rw [baseMemory step]
  exact congrArg (fun x => Store.load P.low b.votes.localBits (Store.store P.low x)) result

private theorem onUpper (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (shape : Shape m (Caller.upper P n i)) :
    seamMemory P (n+1) i z := by
  let x := (Caller.upper P n i).blur
  let cfg := p.cfg x.s
  obtain ⟨r,w⟩ := Loading.installedAt same step occupied shape
  refine ⟨⟨rfl,rfl⟩,cfg.upperUtility,Access.cut x,adv x,Access.same x,r,w.trans ?_⟩
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  rw [Caller.Field.portsAt,config,← codec]
  exact congrArg (fun e : Effect => Store.load x.s r (Store.store x.s e.mail))
    (Access.reply p x)

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem readStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    seamMemory a.frame n i z := by
  cases n with
  | zero => exact onGround rfl rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact onUpper (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied
      ((a.funded n arg).shape _ rfl)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

