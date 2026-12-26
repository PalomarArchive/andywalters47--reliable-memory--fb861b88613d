module

public import Gacs.Paper.Frontier.CallerObstruction
public import Gacs.Paper.Uniform.LiveCallerTransfer

/-! §19.11. Every actual caller gives the local old-source interface. At the physical floor this uses the Store.read packing. Higher floors use registered, the implementation of the fixed literal and the charged command bus. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller.Last (provides)
def serves (P : Tower) (n : ℕ) (x y : (P.floor n).S) :=
  provides (P.cell n x).2 (bank P n x) (bank P n y).narrow

theorem physicalRead (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    serves P 0 i.center z := by
  let q := neighborhood P.low (triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  have bits : ∀ k < Live.Ribbon.count, (bank P 0 z).narrow k = b.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low b.votes.localBits b).2.2.2
  rw [serves,Tower.cell,bank,oldTag step]
  apply Live.Caller.Last.literal (Physical.config P.low P.jobs) (Physical.old q) setup
  rw [← codec]
  exact bits

theorem upperRead (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live) (shape : Shape m (upper P n i)) :
    serves P (n+1) i.center z := by
  have b := registered same step occupied shape
  apply Live.Caller.Last.literal (p.cfg (P.lev (n+1))) (input (upper P n i).blur) setup
  rw [← codec]
  exact b.narrow

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem actual {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    serves a.frame n i.center z := by
  cases n with
  | zero => exact physicalRead rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact upperRead (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl act occupied
      ((a.funded n arg).shape _ rfl)

theorem offers {x y : j.L.S}
    (act : Ten.allowed j.M.L j.M.Tr x y) (kept : (j.cell y).2.kind = .member) :
    provides (j.cell x).2 (bank a.frame j.n x) (bank a.frame j.n y).narrow := by
  obtain ⟨i,rfl,q⟩ := act
  exact actual (n:=j.n) a q (by change (j.cell y).2.kind.live;rw [kept];decide)

end
end Gacs.Paper.Frontier.Caller

