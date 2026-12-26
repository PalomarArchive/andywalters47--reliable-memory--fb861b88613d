module

public import Gacs.Paper.Frontier.Rack23

/-! §18.1. Signal E on real cells. A real switch of an occupied cell that keeps its
address stores exactly the light its call computed at the row it read. Nothing is asked
of ages, phases, neighbours or senders. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Glow23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open Caller Caller.Field Gacs.Paper.Uniform.Live.Desk.Wave
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

/-- The light a memory stores for a lane. -/
def glow (m : Memory) (k l : Bool) : Bool := (m.rack k l .age).any Stamp.adj

/-- The age marker is always written, so its spare bit is always the computed one. -/
theorem marked (s : Level) (i : Ten.Input Card) (k l b : Bool) :
    (Sign23.stampIt b .age (Pace23.writeback (Pace23.atLevel s) i k l
      (Pace23.step (Pace23.atLevel s) i k l) .age)).any Stamp.adj = b := by
  have q := (stages s).1
  have clk : ∃ f, (Pace23.step (Pace23.atLevel s) i k l).clock =
      Pace23.marker i.center.here (i.center.mail k l .age) f := by
    unfold Pace23.step
    dsimp only
    split <;> exact ⟨_,rfl⟩
  obtain ⟨f,cf⟩ := clk
  have ea : Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) .age =
      some (Pace23.marker i.center.here (i.center.mail k l .age) f) := by
    have w : Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) .age =
        ageSeal s .age l i.center.here .guarded
          (fence s .guarded (some (Pace23.step (Pace23.atLevel s) i k l).clock)) := by
      unfold Pace23.writeback
      cases h : (Pace23.step (Pace23.atLevel s) i k l).taken <;> simp [Pace23.Call.edit,Mutation.replace] <;> rfl
    rw [w,cf]
    have ix : indexed s (Pace23.marker i.center.here (i.center.mail k l .age) f) := by
      refine ⟨rfl,?_⟩
      change (if f then 2 else Pace23.rest (i.center.mail k l .age)-1) < s.Q
      have : Pace23.rest (i.center.mail k l .age) ≤ 2 := min_le_left _ _
      split <;> omega
    rw [show fence s .guarded (some _) = some _ from ite_eq_left ix]
    unfold ageSeal
    dsimp only
    split
    · exact ite_eq_left ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    rfl
  rw [ea]; rfl

/-- One guarded call, stored and reloaded. -/
theorem local_glow {s : Level} (v : Ten.Input View) (k l : Bool)
    (aux : ℕ) (crossing adv same : Bool) (p : Panel)
    (young : v.center.head.age < s.U)
    (own : ∀ l f, Line23.Dated s (v.center.old.rack k l f))
    (up : ∀ l f, Line23.Dated s ((v.side (!k)).old.rack k l f)) :
    glow (Store.load s p (Store.store s (issueWith Live.Recover.Receiver.program s
      ⟨.guarded,305,aux⟩ v crossing adv same).mail)) k l =
      Sign23.bit s (Live.ports v View.card) same k l := by
  have ok := Line23.written_ok (s:=s) (Live.ports v View.card) k l young own up .age
    (Sign23.bit s (Live.ports v View.card) same k l)
  have e : (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ v crossing adv same).mail.rack k l .age =
      Sign23.stampIt (Sign23.bit s (Live.ports v View.card) same k l) .age
        (Pace23.writeback (Pace23.atLevel s) (Live.ports v View.card) k l
          (Pace23.step (Pace23.atLevel s) (Live.ports v View.card) k l) .age) := by
    rw [Rack23.rack_eq]; rfl
  unfold glow
  rw [Store.stamp _ _ _ _ _ _ (by rw [e]; exact ok),e]
  exact marked s _ k l _

variable {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

/-- A call with its word `same`. -/
def steady (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S) (same : Bool) :=
  Caller.Field.coupled (P.lev n) (Caller.Field.portsAt P n q) (P.cell n q.center).2 (Caller.bank P n q.center) ∧
  ∃ aux crossing adv panel, Caller.bank P n y = Store.load (P.lev n) panel
    (Store.store (P.lev n) (issueWith Live.Recover.Receiver.program (P.lev n)
      ⟨.guarded,305,aux⟩ (Caller.Field.portsAt P n q) crossing adv same).mail)

theorem onGround (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded) {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) :
    steady P 0 i z
      (decide ((P.cell 0 z).2.core.val.addr.val = (P.cell 0 i.center).2.core.val.addr.val)) := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  have still : decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.addr.val = raw.center.2.core.val.addr.val) =
      decide ((P.cell 0 z).2.core.val.addr.val = (P.cell 0 i.center).2.core.val.addr.val) := by
    have c := baseControl step
    rw [Physical.control] at c
    have k : (Control.step P.low raw).kind ≠ .vac := filled P.low _ (Caller.triple P i)
    have e : (P.cell 0 z).2.core = (Control.step P.low raw).core :=
      (congrArg Control.D.core c).trans (Control.put_core _ _)
    have o : (P.cell 0 i.center).2.core = raw.center.2.core := by
      erw [Tower.cell,oldTag step]; rfl
    refine decide_eq_decide.mpr ⟨fun h => ?_,fun h => ⟨k,?_⟩⟩
    · have q := h.2
      rw [← e,← o] at q; exact q
    rw [← e,← o]; exact h
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have result : b = (issueWith Live.Recover.Receiver.program P.low ⟨.guarded,305,cfg.upperUtility⟩
      (Caller.Field.portsAt P 0 i) (Live.Caller.copiedNow P.low m) act
      (decide ((P.cell 0 z).2.core.val.addr.val = (P.cell 0 i.center).2.core.val.addr.val))).mail := by
    rw [Caller.Field.portsAt,same,← codec,← still]
    change (Live.switchWith P.jobs.codec cfg m).effect.mail = _
    rw [Live.Caller.reply]
  refine ⟨?_,cfg.upperUtility,Live.Caller.copiedNow P.low m,act,b.votes.localBits,?_⟩
  · erw [Caller.bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  rw [baseMemory step]
  exact congrArg (fun x => Store.load P.low b.votes.localBits (Store.store P.low x)) result

theorem onUpper (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (shape : Shape m (Caller.upper P n i)) : steady P (n+1) i z
      (decide ((P.cell (n+1) z).2.core.val.addr.val = (P.cell (n+1) i.center).2.core.val.addr.val)) := by
  let x := (Caller.upper P n i).blur
  let cfg := p.cfg x.s
  obtain ⟨r,w⟩ := Loading.installedAt same step occupied shape
  have still : Access.same x =
      decide ((P.cell (n+1) z).2.core.val.addr.val = (P.cell (n+1) i.center).2.core.val.addr.val) := by
    have c := headReturned same step
    rw [p.applied] at c
    have k := occupied.1
    erw [c,Control.put_kind] at k
    have e := congrArg Control.D.core c
    erw [Control.put_core] at e
    refine decide_eq_decide.mpr ⟨fun h => ?_,fun h => ⟨k,?_⟩⟩
    · have q := h.2
      rw [Access.seen] at q
      exact ((congrArg (fun z => z.val.addr.val) e).trans q)
    rw [Access.seen]
    refine Eq.trans ?_ h
    exact (congrArg (fun z => z.val.addr.val) e).symm
  refine ⟨⟨rfl,rfl⟩,cfg.upperUtility,Access.cut x,adv x,r,w.trans ?_⟩
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  rw [Caller.Field.portsAt,config,← codec,← still]
  exact congrArg (fun e : Effect => Store.load x.s r (Store.store x.s e.mail))
    (Access.reply p x)

theorem glowAt (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S)
    {same : Bool} (step : steady P n q y same) (k l : Bool) :
    glow (Caller.bank P n y) k l =
      Sign23.bit (P.lev n) (Live.ports (Caller.Field.portsAt P n q) View.card) same k l := by
  obtain ⟨⟨head,old⟩,aux,crossing,adv,p,h⟩ := step
  refine (congrArg (fun m => glow m k l) h).trans ?_
  refine local_glow (s:=P.lev n) (Caller.Field.portsAt P n q) k l aux crossing adv same p ?_ ?_
    (fun l f => Rack23.side_dated P n q (!k) k l f)
  · exact (congrArg Face.age head).trans_lt (P.cell n q.center).2.core.val.age.isLt
  exact fun l f => (congrArg (fun m : Memory => Line23.Dated (P.lev n) (m.rack k l f)) old).mpr
    (Rack23.bank_dated P n _ k l f)

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))

theorem steadyStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    steady a.frame n i z
      (decide ((a.frame.cell n z).2.core.val.addr.val = (a.frame.cell n i.center).2.core.val.addr.val)) := by
  cases n with
  | zero => exact onGround rfl rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact onUpper (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied
      ((a.funded n arg).shape _ rfl)

/-- §18.1. A cell that was not occupied at its read comes out with no light on any lane:
a birth writes none. -/
theorem dark_birth {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (vacant : ¬(a.frame.cell n i.center).2.kind.live) (k l : Bool) :
    glow (Caller.bank a.frame n z) k l = false := by
  have st := steadyStep a act occupied
  rw [glowAt a.frame n _ _ st k l]
  obtain ⟨⟨head,-⟩,-⟩ := st
  have dead : (Live.ports (Caller.Field.portsAt a.frame n i) View.card).center.here.live = false := by
    change (Caller.Field.portsAt a.frame n i).center.head.live = false
    rw [head]; exact decide_eq_false vacant
  unfold Sign23.bit
  rw [dead]; simp

#print axioms dark_birth
end

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Rack23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {u t : Time}

/-- §18.1. The stored light after one real switch. -/
theorem glowStep (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live)
    (addr : (a.frame.cell j.n (j.h x t)).2.core.val.addr.val = (a.frame.cell j.n (j.h x u)).2.core.val.addr.val)
    (k l : Bool) :
    glow (Caller.bank a.frame j.n (j.h x t)) k l =
      Sign23.bit (a.frame.lev j.n) (rowAt a j x u) true k l := by
  refine (glowAt a.frame j.n _ _ (steadyStep a call.called live) k l).trans ?_
  exact congrArg (fun b => Sign23.bit (a.frame.lev j.n) (rowAt a j x u) b k l) (decide_eq_true addr)

/-- §18.1. The stored light after any real switch: none if the address moved. -/
theorem glowAny (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live) (k l : Bool) :
    glow (Caller.bank a.frame j.n (j.h x t)) k l =
      Sign23.bit (a.frame.lev j.n) (rowAt a j x u)
        (decide ((a.frame.cell j.n (j.h x t)).2.core.val.addr.val =
          (a.frame.cell j.n (j.h x u)).2.core.val.addr.val)) k l :=
  glowAt a.frame j.n _ _ (steadyStep a call.called live) k l

/-- §18.1. A light after a real switch was earned at its read: the cell kept its address,
stood on the lane, and either is a safe sending end or read a lit cell behind it. -/
theorem traced (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live) {k l : Bool}
    (on : glow (Caller.bank a.frame j.n (j.h x t)) k l = true) :
    (a.frame.cell j.n (j.h x t)).2.core.val.addr.val = (a.frame.cell j.n (j.h x u)).2.core.val.addr.val ∧
    (rowAt a j x u).center.here.live = true ∧
    Sign23.lane (a.frame.lev j.n) l (Sign23.coord (a.frame.lev j.n) k (rowAt a j x u).center.here.addr) = true ∧
    Sign23.cause (a.frame.lev j.n) (rowAt a j x u) k l = true := by
  rw [glowAny a j call live k l] at on
  unfold Sign23.bit at on
  simp only [Bool.and_eq_true,decide_eq_true_eq] at on
  exact ⟨on.1,on.2.1,on.2.2.1,on.2.2.2⟩

#print axioms glowStep
#print axioms traced
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Glow23
