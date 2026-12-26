module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.CrossingGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Caller
open scoped Control

def acted (s : Level) (x : Control.D s) (prior out : Memory) :=
  x.kind = .member → x.core.val.age.val < s.U-1 →
  ∃ (cfg : Live.Config) (q : Ten.Input View) (march : Bool),
    cfg.mode = .guarded ∧ cfg.setup = 305 ∧
    q.center.head.member = true ∧ q.center.head.germ = false ∧
    q.center.head.addr = x.core.val.addr.val ∧ q.center.head.age = x.core.val.age.val ∧
    q.center.old = prior ∧
    ∀ k < Live.Ribbon.count, out.narrow k =
      (issueWith Recover.Receiver.program s cfg q false march).mail.narrow k

theorem actuate {s : Level} {n : ℕ} {out : Memory} (cfg : Live.Config)
    (q : Ten.Input (Live.Cell s n)) (mode : cfg.mode = .guarded)
    (setup : cfg.setup = 305)
    (rows : ∀ k < Live.Ribbon.count, out.narrow k =
      (switchWith Recover.Receiver.program cfg q).effect.mail.narrow k) :
    acted s q.center.raw.2 q.center.scalar out := by
  intro old early
  let r := ports q Live.Cell.raw
  let d := Control.step s r
  let march := decide (d.kind ≠ .vac ∧ d.core.val.age.val ≠ r.center.2.core.val.age.val)
  refine ⟨cfg,looks q,march,mode,setup,decide_eq_true old,
    decide_eq_false (show q.center.raw.2.kind ≠ .germ by rw [old];decide),rfl,rfl,rfl,?_⟩
  intro k paid
  rw [rows k paid,Live.Caller.reply,Live.Caller.no cfg Recover.Receiver.program q (.inl early.ne)]
  exact congrFun (Gacs.Paper.Uniform.Live.Deck23.same_narrow _ _ _ _ _ _ _) k

def played (P : Tower) (n : ℕ) (x y : (P.floor n).S) :=
  acted (P.lev n) (P.cell n x).2 (Caller.bank P n x) (Caller.bank P n y)

theorem atBase {P : Tower} {q : Caller.Source P} {y : (P.floor 0).S}
    (mode : P.jobs.mode = .guarded) (setup : P.jobs.setup = 305)
    (program : P.jobs.codec = Recover.Receiver.program)
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr q y) :
    played P 0 q.center y := by
  let x := neighborhood P.low (Caller.triple P q)
  let out := (Physical.switch P.jobs x).effect.mail
  have bits : ∀ k < Live.Ribbon.count, (Caller.bank P 0 y).narrow k = out.narrow k := by
    rw [baseMemory step]
    exact (Store.read_fields P.low out.votes.localBits out).2.2.2
  rw [played,Tower.cell,Caller.bank,oldTag step]
  apply actuate (Physical.config P.low P.jobs) (Physical.old x) mode setup
  rw [←program]
  exact bits

theorem atUpper {P : Tower} {n : ℕ} {q : Ten.Input (P.floor (n+1)).S} {y : (P.floor (n+1)).S}
    (eq : Equipped P (Recover.Receiver.literal 305 128))
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr q y)
    (live : (P.cell (n+1) y).2.kind.live) :
    played P (n+1) q.center y := by
  let arg : Ten.Input (P.floor (n+2)).S :=
    ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  have b := Caller.registered eq.rule step live ((eq.job (n+1) arg).shape _ rfl)
  exact actuate ((Recover.Receiver.plan 305).cfg (P.lev (n+1)))
    (Access.input (Caller.upper P n q).blur) rfl rfl b.narrow

theorem actual (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) {x y : j.L.S}
    (step : Ten.allowed j.M.L j.M.Tr x y)
    (live : (j.cell y).2.kind.live) :
    acted j.s (j.cell x).2 (Caller.bank a.frame j.n x) (Caller.bank a.frame j.n y) := by
  obtain ⟨q,rfl,step⟩ := step
  have all (n : ℕ) (i : Ten.Input (a.frame.floor n).S) (out : (a.frame.floor n).S)
      (call : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i out)
      (ok : (a.frame.cell n out).2.kind.live) : played a.frame n i.center out := by
    cases n with
    | zero => exact atBase rfl rfl rfl call
    | succ n => exact atUpper (sized a) call ok
  exact all j.n q y step live

end
end Gacs.Paper.Frontier.WorkBand.Crossing
