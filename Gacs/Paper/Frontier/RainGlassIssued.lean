module

public import Gacs.Paper.Frontier.RainGlassAfterGoal
public import Gacs.Paper.Frontier.CallerFullPort

/-! The actual writer issues the observable narrow rows at both crossing values, at the base and every higher level. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Live.Desk
theorem baseIssued (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    Issued P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  refine ⟨cfg.upperUtility,act,Live.Caller.copiedNow P.low m,?_,?_⟩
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


theorem higherIssued (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (shape : Shape m (upper P n i)) :
    Issued P (n+1) i z := by
  let x := (upper P n i).blur
  let cfg := p.cfg x.s
  have f := registered same step occupied shape
  refine ⟨cfg.upperUtility,adv x,Access.cut x,⟨rfl,rfl⟩,?_⟩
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

theorem allIssued {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    Issued a.frame n i z := by
  cases n with
  | zero => exact baseIssued rfl rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact higherIssued (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied
      ((a.funded n arg).shape _ rfl)


theorem issued : IssuedGoal := by
  intro g K a n i z step occ
  exact allIssued a step occ

end
end Gacs.Paper.Frontier.Cradle.Glass




