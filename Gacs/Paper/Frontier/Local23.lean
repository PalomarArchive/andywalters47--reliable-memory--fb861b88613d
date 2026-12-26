module

public import Gacs.Paper.Frontier.Rail23
public import Gacs.Paper.Frontier.ReceiptCut

/-! §18.3. A real member switch before Compute applies the receiver's selection rule to
the row it read: the latch and the receiver's own bits, with the lane's own tap. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Local23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open Caller Caller.Field
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

/-- The whole stored memory of a call that does not cross. -/
def stored (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  Caller.Field.coupled (P.lev n) (Caller.Field.portsAt P n q) (P.cell n q.center).2 (Caller.bank P n q.center) ∧
  ∃ aux adv same panel, Caller.bank P n y = Store.load (P.lev n) panel
    (Store.store (P.lev n) (issueWith Live.Recover.Receiver.program (P.lev n)
      ⟨.guarded,305,aux⟩ (Caller.Field.portsAt P n q) false adv same).mail)

private theorem ground (codec : P.jobs.codec = Live.Recover.Receiver.program) (setup : P.jobs.setup = 305)
    (mode : P.jobs.mode = .guarded) {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    (open' : (P.cell 0 i.center).2.core.val.age.val ≠ P.low.U-1) : stored P 0 i z := by
  let q := neighborhood P.low (Caller.triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let m := Physical.old q
  let cfg := Physical.config P.low P.jobs
  let raw := Live.ports m Live.Cell.raw
  let act := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.age.val ≠ raw.center.2.core.val.age.val)
  let still := decide ((Control.step P.low raw).kind ≠ .vac ∧
    (Control.step P.low raw).core.val.addr.val = raw.center.2.core.val.addr.val)
  have ready : Live.Caller.copiedNow P.low m = false := by
    erw [Tower.cell,oldTag step] at open'
    exact Live.Caller.no cfg P.jobs.codec m (Or.inl open')
  have same : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Physical.config;rw [mode,setup]
  have result : b = (issueWith Live.Recover.Receiver.program P.low ⟨.guarded,305,cfg.upperUtility⟩
      (Caller.Field.portsAt P 0 i) false act still).mail := by
    rw [Caller.Field.portsAt,same,← codec]
    change (Live.switchWith P.jobs.codec cfg m).effect.mail = _
    rw [Live.Caller.reply,ready]
  refine ⟨?_,cfg.upperUtility,act,still,b.votes.localBits,?_⟩
  · erw [Caller.bank,Tower.cell,oldTag step];exact ⟨rfl,rfl⟩
  rw [baseMemory step]
  exact congrArg (fun x => Store.load P.low b.votes.localBits (Store.store P.low x)) result

private theorem higher (codec : p.codec = Live.Recover.Receiver.program) (setup : p.setup = 305)
    (mode : p.mode = .guarded) (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (open' : (P.cell (n+1) i.center).2.core.val.age.val ≠ (P.lev (n+1)).U-1)
    (shape : Shape m (Caller.upper P n i)) : stored P (n+1) i z := by
  let x := (Caller.upper P n i).blur
  let cfg := p.cfg x.s
  obtain ⟨r,w⟩ := Loading.installedAt same step occupied shape
  have ready : Access.cut x = false := decide_eq_false (fun q => open' q.1.1)
  refine ⟨⟨rfl,rfl⟩,cfg.upperUtility,adv x,Access.same x,r,w.trans ?_⟩
  have config : (⟨.guarded,305,cfg.upperUtility⟩ : Live.Config) = cfg := by
    unfold cfg Plan.cfg;rw [mode,setup]
  rw [Caller.Field.portsAt,config,← codec]
  refine (congrArg (fun e : Effect => Store.load x.s r (Store.store x.s e.mail))
    (Access.reply p x)).trans ?_
  rw [ready]; rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))

theorem storedStep {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live)
    (open' : (a.frame.cell n i.center).2.core.val.age.val ≠ (a.frame.lev n).U-1) :
    stored a.frame n i z := by
  cases n with
  | zero => exact ground rfl rfl rfl act open'
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact higher (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl rfl act occupied open'
      ((a.funded n arg).shape _ rfl)

/-- Every latch read from storage fits storage. -/
theorem loaded (s : Level) (r : Panel) (x : ℕ) : (Store.latch s).ok (Store.load s r x).latch :=
  ((Store.format s).valid (x%2^Store.size s)).2.1

theorem bank_ok (P : Tower) (n : ℕ) (z : (P.floor n).S) :
    (Store.latch (P.lev n)).ok (Caller.bank P n z).latch := by
  cases n with
  | zero =>
    rw [Caller.bank]
    split
    · exact ⟨trivial,⟨(fun _ h => nomatch h),trivial,trivial,trivial,Nat.two_pow_pos _⟩,
        (fun _ h => nomatch h),trivial,trivial,trivial,Nat.two_pow_pos _⟩
    exact loaded P.low _ _
  | succ n =>
    let x := Seventeen.Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0
    exact loaded (P.lev (n+1)) (panel .center x) (Live.Access.inner .center x)

/-- A latch that fits is stored whole. -/
theorem kept (s : Level) (r : Panel) (m : Memory) (fit : (Store.latch s).ok m.latch) :
    (Store.load s r (Store.store s m)).latch = m.latch := by
  rw [Store.load,Nat.mod_eq_of_lt (Store.fits s m)]
  simp only [Store.store,Store.format,Digits.components,Store.strip,Store.replace]
  exact (Store.latch s).read _ fit

/-- A stored memory is the selection it came from; bits the receiver does not own are free. -/
theorem selects (s : Level) (aux : ℕ) (w : Ten.Input View) (adv same : Bool) (r : Panel)
    (mem : w.center.head.member = true) (young : w.center.head.age < s.compute)
    (fit : (Store.latch s).ok w.center.old.latch) :
    let m := Store.load s r (Store.store s (issueWith Live.Recover.Receiver.program s
      ⟨.guarded,305,aux⟩ w false adv same).mail)
    m = Seal23.select s.Q (Seal23.spacing s) w.center.head.addr.toNat w.center.head.age w
      (Deck23.tap s w (Deck23.heard w)) m := by
  dsimp only
  have hot : Seal23.hot s ⟨.guarded,305,aux⟩ w.center.head false = true := by
    simp [Seal23.hot,mem,young,show (Reading.guarded == Reading.guarded) = true from rfl]
  have e : (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ w false adv same).mail =
      Seal23.select s.Q (Seal23.spacing s) w.center.head.addr.toNat w.center.head.age w
        (Deck23.tap s w (Deck23.heard w))
        (rawIssue Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ w false adv same).mail := by
    unfold issueWith
    rw [Seal23.patch_mail,ite_eq_left hot]
  have f := Store.read_fields s r (issueWith Live.Recover.Receiver.program s
    ⟨.guarded,305,aux⟩ w false adv same).mail
  have l := kept s r (issueWith Live.Recover.Receiver.program s
    ⟨.guarded,305,aux⟩ w false adv same).mail (by rw [e]; exact fit)
  generalize Store.load s r _ = m at f l ⊢
  rw [e] at f l
  have latch : m.latch = (Seal23.select s.Q (Seal23.spacing s) w.center.head.addr.toNat
      w.center.head.age w (Deck23.tap s w (Deck23.heard w)) m).latch := l
  have narrow : m.narrow = (Seal23.select s.Q (Seal23.spacing s) w.center.head.addr.toNat
      w.center.head.age w (Deck23.tap s w (Deck23.heard w)) m).narrow := by
    funext q
    by_cases h : q < 19
    · have z := f.2.2.2 q (h.trans (by decide))
      interval_cases q <;> first | rfl | exact z
    unfold Seal23.select
    dsimp only
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega)]
  exact congrArg₂ (fun l q => ({m with latch := l, narrow := q} : Memory)) latch narrow

end

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {u t : Time}

theorem before_end (s : Level) {n : ℕ} (h : n < s.compute) : n ≠ s.U-1 := by
  have := stages s; omega

/-- §18.3. One real switch read by a member before Compute. -/
theorem selectStep (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live)
    (mem : (a.frame.cell j.n (j.h x u)).2.kind = .member)
    (young : ageAt j x u < (a.frame.lev j.n).compute) :
    let v := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)
    let m := Caller.bank a.frame j.n (j.h x t)
    v.center.old = Caller.bank a.frame j.n (j.h x u) ∧
    m = Seal23.select (a.frame.lev j.n).Q (Seal23.spacing (a.frame.lev j.n))
      (a.frame.cell j.n (j.h x u)).2.core.val.addr.val.toNat (ageAt j x u) v
      (Deck23.tap (a.frame.lev j.n) v (Deck23.heard v)) m := by
  obtain ⟨⟨head,old⟩,aux,adv,same,r,h⟩ := storedStep (n:=j.n) a call.called live (before_end _ young)
  dsimp only
  refine ⟨old,?_⟩
  have age : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.age = ageAt j x u :=
    congrArg Face.age head
  have addr : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.addr =
    (a.frame.cell j.n (j.h x u)).2.core.val.addr.val := congrArg Face.addr head
  have key := selects (a.frame.lev j.n) aux
    (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) adv same r
    ((congrArg Face.member head).trans (decide_eq_true mem)) (lt_of_eq_of_lt age young)
    ((congrArg (fun m : Memory => (Store.latch (a.frame.lev j.n)).ok m.latch) old).mpr (bank_ok _ _ _))
  rw [age,addr] at key
  exact h.trans (key.trans (congrArg _ h.symm))

#print axioms storedStep
#print axioms selects
#print axioms selectStep
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Local23
