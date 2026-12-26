module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.CallerPort

/-! §§9,10,19.7. The row reader is the canonical caller at the actual old neighborhood, including the right processor terminal. Only the unused advance and auxiliary width are existential at this projection. -/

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

def full (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  let q := portsAt P n arg
  ∃ (aux : ℕ) (advance : Bool),
    coupled (P.lev n) q (P.cell n arg.center).2 (bank P n arg.center) ∧
    ∀ k < Live.Ribbon.count, (bank P n y).narrow k =
      (issueWith Live.Recover.Receiver.program (P.lev n) ⟨.guarded,305,aux⟩ q false advance).mail.narrow k

def precise (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  let q := portsAt P n arg
  ∃ (advance : Bool),
    coupled (P.lev n) q (P.cell n arg.center).2 (bank P n arg.center) ∧
    ∀ k < Live.Ribbon.count, (bank P n y).narrow k =
      (issueWith Live.Recover.Receiver.program (P.lev n) ⟨.guarded,305,Access.utility (P.lev n).next⟩ q false advance).mail.narrow k

theorem portBase (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) :
    precise P 0 i z := by
  let q := neighborhood P.low (triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  refine ⟨act,?_,?_⟩
  · erw [bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  have ready : Live.Caller.copiedNow P.low m = false := by
    erw [Tower.cell,oldTag step] at open'
    exact Live.Caller.no cfg P.jobs.codec m (Or.inl open')
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have bits : ∀ k < Live.Ribbon.count, (bank P 0 z).narrow k = b.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low b.votes.localBits b).2.2.2
  intro k l
  rw [portsAt]
  change _ = (issueWith Live.Recover.Receiver.program P.low ⟨.guarded,305,cfg.upperUtility⟩ (looks m) false act).mail.narrow k
  rw [bits k l,same,← codec]
  change (Live.switchWith P.jobs.codec cfg m).effect.mail.narrow k = _
  rw [Live.Caller.reply,ready]
  exact congrFun (Gacs.Paper.Uniform.Live.Deck23.same_narrow _ _ _ _ _ _ _) k


theorem portHigher (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (open' : (P.cell (n+1) i.center).2.core.val.age.val ≠ (P.lev (n+1)).U-1)
    (shape : Shape m (upper P n i)) :
    precise P (n+1) i z := by
  let x := (upper P n i).blur
  let cfg := p.cfg x.s
  have f := registered same step occupied shape
  refine ⟨adv x,⟨rfl,rfl⟩,?_⟩
  have ready : Access.cut x = false := decide_eq_false (fun q => open' q.1.1)
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  intro k l
  rw [portsAt]
  change _ = (issueWith Live.Recover.Receiver.program x.s ⟨.guarded,305,cfg.upperUtility⟩ (looks (input x)) false (adv x)).mail.narrow k
  rw [f.narrow k l,config,← codec]
  change (p.call x).effect.mail.narrow _ = _
  rw [Access.reply,ready]
  exact congrFun (Gacs.Paper.Uniform.Live.Deck23.same_narrow _ _ _ _ _ _ _) k

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem preciseStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    precise a.frame n i z := by
  cases n with
  | zero => exact portBase rfl rfl rfl act open'
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact portHigher (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)


theorem fullStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    full a.frame n i z := by
  exact ⟨Access.utility (a.frame.lev n).next,preciseStep a act occupied open'⟩

end Field

end
end Gacs.Paper.Frontier.Caller

