module

public import Gacs.Paper.Frontier.CallerScene
public import Gacs.Paper.Frontier.CallerPeerInput

/-! §§10,19.11. A live member port of the simulated alphabet survives both masks, then the fixed reader recovers its previous scalar register at exactly that port. Apply the base and simulated readers to their actual callers. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
namespace Field

theorem upperSide (P : Tower) (arg : Ten.Input (P.floor (n+1)).S) (r : Bool)
    (live : (P.cell (n+1) (arg.side r)).2.kind = .member) :
    seen ((looks (input (upper P n arg).blur)).side r) (bank P (n+1) (arg.side r)) := by
  let x := upper P n arg
  let q := input x.blur
  obtain ⟨hue,e⟩ := upper_member arg r live
  have c : (q.side r).raw.2.kind = .member := by
    have d : (q.side r).raw.2 = (x.blur.data.side r).2.1 := by cases r <;> rfl
    rw [d,e]
    exact live
  have h := rawSeen q r c
  refine ⟨h.1,h.2.trans ?_⟩
  let aux (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Nat.ofBits (((P.slots n).bus (P.lev n)).utilityOfAux z.2.2)
  let center (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Store.load (P.lev (n+1)) (fun _ _ => false)
      (Table.high Access.Local (aux z) / Boot.base x / Boot.base x)
  have back : (q.side r).scalar.narrow = (center (x.blur.data.side r)).narrow := by
    cases r <;> rfl
  rw [back,e];rfl

theorem atBase (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) :
    feeds P 0 i z := by
  let q := neighborhood P.low (triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  refine ⟨cfg.upperUtility,act,looks m,?_,bottomSide P i,?_⟩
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
  rw [bits k l,same,← codec]
  change (Live.switchWith P.jobs.codec cfg m).effect.mail.narrow k = _
  rw [Live.Caller.reply,ready]
  rfl

end Field

end
end Gacs.Paper.Frontier.Caller

