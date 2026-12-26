module

public import Gacs.Paper.Frontier.ReceiptRenewCut

/-! §§9, 19.4 and 19.12. The installed control and the reloaded serialized latch agree at both the bottom and every positive floor, including a live germ's first Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

theorem bottom {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (hit : Crossed (P.cell 0 i.center).2 (P.cell 0 z).2) :
    (bank P 0 z).latch = {} := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  rw [baseControl step,Tower.cell,oldTag step] at hit
  rw [baseMemory step]
  exact cleared (Physical.config P.low P.jobs) P.jobs.codec (Physical.old q) hit b.votes.localBits

theorem higher (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (shape : Shape m (Caller.upper P n i))
    (hit : Crossed (P.cell (n+1) i.center).2 (P.cell (n+1) z).2) :
    (bank P (n+1) z).latch = {} := by
  obtain ⟨r,stored⟩ := installedAt same step
    (show (P.cell (n+1) z).2.kind.live by rw [hit.2.1];decide) shape
  rw [headReturned same step] at hit
  rw [stored]
  exact cleared (p.cfg (P.lev (n+1))) p.codec (input (Caller.upper P n i).blur) hit r

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi b : Time} {i k : ℕ}
local notation "Bank" => Caller.bank a.frame j.n

theorem crossing {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (step : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (hit : Crossed (a.frame.cell n i.center).2 (a.frame.cell n z).2) :
    (bank a.frame n z).latch = {} := by
  cases n with
  | zero => exact bottom step hit
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact higher (v:=Live.Recover.Receiver.literal 305 128) rfl step
      ((a.funded n arg).shape _ rfl) hit

theorem reset {x y : j.L.S} (act : Ten.allowed j.M.L j.M.Tr x y)
    (hit : Crossed (j.cell x).2 (j.cell y).2) : (Bank y).latch = {} := by
  obtain ⟨i,rfl,r⟩ := act
  exact crossing (n:=j.n) a r hit

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

