module

public import Gacs.Paper.Frontier.BankPorts

/-! §19.7. Extract the two retained flags from the actual serialized
bottom and upper transitions. The new Rand at the output is arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Memo
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Access Live.Desk Template
open scoped Classical Template.Eval Control
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

def flags (z : Memory) := (z.drawn,z.retained)

def written (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) (z : (P.floor n).S) :=
  let x := (Frontier.Caller.Field.portsAt P n i).center
  flags (bank P n z) = Live.sample ⟨P.lev n,x.head.addr,305⟩ x

theorem bottomFlags (setup : P.jobs.setup = 305)
    {i : Frontier.Caller.Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) :
    written P 0 i z := by
  let q := neighborhood P.low (Frontier.Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let u := Physical.old q
  let cfg := Physical.config P.low P.jobs
  have ready : Live.Caller.copiedNow P.low u = false := by
    erw [Tower.cell,oldTag step] at open'
    exact Live.Caller.no cfg P.jobs.codec u (Or.inl open')
  have bits : flags (bank P 0 z) = flags b := by
    rw [baseMemory step]
    obtain ⟨_,l,h,_⟩ := Store.read_fields P.low b.votes.localBits b
    exact Prod.ext h l
  rw [written,bits,Frontier.Caller.Field.portsAt]
  change flags (Live.switchWith P.jobs.codec cfg u).effect.mail =
    Live.sample ⟨P.low,(looks u).center.head.addr,305⟩ (looks u).center
  rw [Live.Caller.reply,ready,←setup]
  rfl

theorem higherFlags (setup : p.setup = 305)
    (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (open' : (P.cell (n+1) i.center).2.core.val.age.val ≠ (P.lev (n+1)).U-1)
    (shape : Shape m (upper P n i)) :
    written P (n+1) i z := by
  let x := (upper P n i).blur
  have f := registered same step occupied shape
  have ready : Access.cut x = false := decide_eq_false (fun q => open' q.1.1)
  have bits : flags (bank P (n+1) z) = flags (p.call x).effect.mail := Prod.ext f.drawn f.retained
  rw [written,bits,Frontier.Caller.Field.portsAt,Access.reply,ready,←setup]
  rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))

theorem flagStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    written a.frame n i z := by
  cases n with
  | zero => exact bottomFlags rfl act open'
  | succ n =>
    let arg : Desk.Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact higherFlags (v:=Live.Recover.Receiver.literal 305 128) rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)

theorem oldRand (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) :
    (Frontier.Caller.Field.portsAt P n i).center.rand = (P.floor n).L.rand i.center := by
  cases n <;> rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks.Memo
