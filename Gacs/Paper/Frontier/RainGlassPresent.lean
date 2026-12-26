module

public import Gacs.Paper.Frontier.RainGlassMemoryGoal

/-! Two nonvacant letters suffice for the installed serial memory transfer at every level. The real boundary flag also implies terminal age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Live.Desk Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}
def ExactIssue (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  let w := portsAt P n arg
  ∃ (aux : ℕ) (advance crossing : Bool),
    (crossing = true → (P.cell n arg.center).2.core.val.age.val = (P.lev n).U-1) ∧
    coupled (P.lev n) w (P.cell n arg.center).2 (Caller.bank P n arg.center) ∧
    ∀ k < Live.Ribbon.count, (Caller.bank P n y).narrow k =
      (issueWith Live.Recover.Receiver.program (P.lev n) ⟨.guarded,305,aux⟩ w crossing advance).mail.narrow k

theorem bothPresent (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (was : (P.cell (n+1) i.center).2.kind ≠ .vac)
    (occupied : (P.cell (n+1) z).2.kind ≠ .vac) (shape : Shape m (upper P n i)) :
    Desk.Returned (bank P (n+1) z) (p.call (upper P n i).blur).effect.mail := by
  let q := upper P n i
  let g : Boot.Ports q := ⟨z.1,fun _ => z,fun _ => true⟩
  have h : (Template.next q).kind ≠ .vac := by
    erw [headReturned same step,p.chosen] at occupied
    exact occupied
  have e : (z.1,Table.output (machine v) q) = z := Prod.ext rfl (upperRow same step).symm
  have obs : Boot.observe (machine v) q g =
      Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0 := by
    unfold Boot.observe g
    dsimp only
    rw [e]
    rfl
  have b := Desk.registers v q g shape (upper_clean step.1) h was le_rfl
  rw [obs] at b
  exact b

theorem exactFloor (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    ExactIssue P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  refine ⟨cfg.upperUtility,act,Live.Caller.copiedNow P.low m,?_,?_,?_⟩
  · intro eq
    erw [Tower.cell,oldTag step]
    exact (of_decide_eq_true eq).1.1
  · erw [Caller.bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have bits : ∀ k < Live.Ribbon.count, (Caller.bank P 0 z).narrow k = b.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low b.votes.localBits b).2.2.2
  intro k l
  rw [Caller.Field.portsAt]
  rw [bits k l,same,← codec]
  change (Live.switchWith P.jobs.codec cfg m).effect.mail.narrow k = _
  rw [Live.Caller.reply]
  rfl


theorem exactUpper (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (was : (P.cell (n+1) i.center).2.kind ≠ .vac)
    (occupied : (P.cell (n+1) z).2.kind ≠ .vac)
    (shape : Shape m (upper P n i)) :
    ExactIssue P (n+1) i z := by
  let x := (upper P n i).blur
  let cfg := p.cfg x.s
  have f := bothPresent same step was occupied shape
  refine ⟨cfg.upperUtility,adv x,Access.cut x,fun h => (of_decide_eq_true h).1.1,⟨rfl,rfl⟩,?_⟩
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  intro k l
  rw [Caller.Field.portsAt]
  rw [f.narrow k l,config,← codec]
  change (p.call x).effect.mail.narrow _ = _
  rw [Access.reply]
  rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem exactPorts {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (was : (a.frame.cell n i.center).2.kind ≠ .vac)
    (occupied : (a.frame.cell n z).2.kind ≠ .vac) :
    ExactIssue a.frame n i z := by
  cases n with
  | zero => exact exactFloor rfl rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact exactUpper (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act was occupied
      ((a.funded n arg).shape _ rfl)



end
end Gacs.Paper.Frontier.Cradle.Glass


