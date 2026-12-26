module

public import Gacs.Paper.Frontier.CallerReadRow
public import Gacs.Paper.Frontier.ReceiptBand
public import Gacs.Paper.Frontier.RecoverDates

/-! §§9, 11. Read the actual old member views and narrow result of a physical production. Only the uniform instruction literal is parameterized. Neither the bottom nor the upper level can supply a gate result by specification. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open scoped Control
open Caller Caller.Field
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

def feeds (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  ∃ (aux : ℕ) (advance : Bool) (q : Ten.Input View),
    coupled (P.lev n) q (P.cell n arg.center).2 (Caller.bank P n arg.center) ∧
    (∀ r, (P.cell n (arg.side r)).2.kind = .member → seen (q.side r) (Caller.bank P n (arg.side r))) ∧
    ∀ k < Live.Ribbon.count, (Caller.bank P n y).narrow k =
      (issueWith Receiver.program (P.lev n) ⟨.guarded,305,aux⟩ q false advance).mail.narrow k

theorem atBase (codec : P.jobs.codec = Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) :
    feeds P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  refine ⟨cfg.upperUtility,act,looks m,?_,bottomSide P i,?_⟩
  · erw [Caller.bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  have ready : Live.Caller.copiedNow P.low m = false := by
    erw [Tower.cell,oldTag step] at open'
    exact Live.Caller.no cfg P.jobs.codec m (Or.inl open')
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have bits : ∀ k < Live.Ribbon.count, (Caller.bank P 0 z).narrow k = b.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low b.votes.localBits b).2.2.2
  intro k l
  rw [bits k l,same,← codec]
  change (Live.switchWith P.jobs.codec cfg m).effect.mail.narrow k = _
  rw [Live.Caller.reply,ready]
  rfl

theorem atHigher (codec : p.codec = Receiver.program) (setup : p.setup = 305)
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

variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ} (a : Assembly.Sized g K (installed))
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
    exact atHigher (v:=installed) rfl rfl rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)

open Fifteen
def readAt (x : ℤ) (t : Time) := Ten.neighborhood j.M.L j.M.B (atTime j.h t) x

theorem fromLine {x : ℤ} {t w : Time} (call : PhysicalRead j.A x t w)
    (kept : (j.cell (j.h x w)).2.kind = .member)
    (open' : Stage.Ballot.ageAt j x t < j.s.U-1) :
    feeds a.frame j.n (readAt a j x t) (j.h x w) :=
  marked (n:=j.n) a call.called (show (j.cell (j.h x w)).2.kind.live by rw [kept];decide) open'.ne

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving

