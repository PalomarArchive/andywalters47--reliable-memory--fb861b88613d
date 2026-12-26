module

public import Estuary23.BallotDecision
public import Estuary23.ToSignal
public import Gacs.Paper.Frontier.CastHue
public import Estuary23.PayWindow23

/-! Both words request the real side, on the supplied decision dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag Stage.Pending Stage.WindowCost
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle Wings
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c D T : Time} {d : Bool}

/-- No future clearance is needed to read a decision at the current endpoint.
Only a signal after the endpoint needs the full terminal strip there. -/
theorem authorize (e : j.New) : double j e d o x T := by
  intro c cost stamp dry since next here charged permit badge D phase
  let a := Ribbon.receiver305 g
  let bit := !d
  let arg := atMachine a j o (seedAt j.s c) D
  have late : j.s.process < (j.data x T).core.val.age.val :=
    lt_of_le_of_lt le_self_add charged
  have span : BallotSpan j o (seedAt j.s c) D (j.s.Q/2) := by
    rcases phase with h|⟨_,h⟩
    · exact ballotAt h cost
    exact h.ballot
  have data := actualFeedsAtVote a j span
  have good := machineClean a j (o:=o) (lo:=seedAt j.s c) (hi:=D)
  have committed (v : Time) (y : ℤ) (inside : v ∈ Set.Icc (seedAt j.s c) D)
      (mem : belonging j.A o y v) (high : j.s.process < (j.data y v).core.val.age.val) :
      Decision.markedAs (Eval.marked (j.U.Tr arg).1) (j.data y v) := by
    obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) mem
    exact Decision.afterProcessAtVote a j span data good inside i on high
  have full (l : D < T) :
      c+j.s.next.low ≤ D ∧ Stretch j o (seedAt j.s c) D (j.s.Q/2) ∧
      seedAt j.s c+10*j.s.high ≤ D := by
    obtain ⟨lower,b⟩ : c+j.s.next.low ≤ D ∧ Stretch j o (seedAt j.s c) D (j.s.Q/2) := by
      rcases phase with u|p
      · exact u.finish.resolve_left l.ne
      exact p
    have sig := seed_date cost
    have one : seedAt j.s c+j.s.high ≤ c :=
      (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans sig.le
    have paid : seedAt j.s c+(lead j.s:Time)*j.s.high ≤ D := by
      apply b.strip.reached b.time _ b.late
      have young := (stamp.2.1 _ one (sig.ge.trans (add_le_add_left le_self_add _))).2
      change 4*(stateRow j.r j.h o (seedAt j.s c+j.s.high) (j.s.Q/2)).age.val ≤ 3*j.s.Q at young
      have long := fresh_charge b.room
      have q := (stages j.s).1
      unfold openAge
      omega
    exact ⟨lower,b,(add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 10 ≤ lead j.s by unfold lead;omega)) zero_le)).trans paid⟩
  have signal : ∃ t x, t ∈ Set.Icc (seedAt j.s c) D ∧ belonging j.A o x t ∧
      j.s.process < (j.data x t).core.val.age.val ∧ (j.data x t).core.val.growing bit = true := by
    rcases le_or_gt T D with l|l
    · exact ⟨T,x,⟨le_self_add.trans ((seed_date cost).le.trans since),l⟩,here,late,permit⟩
    obtain ⟨fee,b,pay⟩ := full l
    have bud := Residual.budget j.s next fee
    by_contra! absent
    have darken (t : Time) (y : ℤ) (step : D ≤ t+2*j.s.high)
        (past : t ≤ D) (h : belonging j.A o y t) : dark bit (j.data y t) (2*j.s.Q) := by
      obtain ⟨left,high⟩ := nearEnd (g:=g) (j:=j) b pay past step h
      have after : j.s.process < (j.data y t).core.val.age.val := by omega
      exact ⟨.inr high,Bool.eq_false_iff.mpr (absent t y ⟨left,past⟩ h after)⟩
    have start : leadIn j.s c+10*j.s.high ≤ D :=
      (add_le_add_left (show leadIn j.s c ≤ seedAt j.s c from le_self_add) _).trans pay
    have quiet := episode (g:=g) (j:=j) (bit:=bit) dry start bud.2.1 bud.2.2 darken
      _ le_rfl T x le_rfl (l.le.trans le_self_add) bud.1 here
    exact Bool.noConfusion (quiet.2.symm.trans permit)
  obtain ⟨u,y,int,own,high,on⟩ := signal
  have made := committed u y int own high
  have call : (!( !Control.retainVote (j.U.Tr arg).1) && (j.U.Tr arg).1.approval bit) = true :=
    (congrFun made.2.1 bit).symm.trans on
  have code := vote_issued a j arg
  rw [Finish.issuedExact a j good] at code
  have valid : (!Control.retainVote (j.U.Tr arg).1) = false ∧ (j.U.Tr arg).1.approval bit = true :=
    by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using call
  have off : decide (arg.center.2.1.kind = .vac ∨ (j.U.Tr arg).1.kind = .vac) = false :=
    code.symm.trans valid.1
  have both := not_or.mp (of_decide_eq_false off)
  obtain ⟨keep,live⟩ := both
  have approval := valid.2
  have act : Control.Follows (Fourteen.ports (Control.alphabet j.s.next) (Upper.select arg)) (j.U.Tr arg).1 := by
    change Control.Follows _ (Upper.rule (s := atLevel a.design.base j.n) (a.design.slots j.n) a.design.program.rules (a.design.args j.n) arg).1
    rw [Upper.rule_head (s := atLevel a.design.base j.n) (a.design.slots j.n) a.design.program.rules (a.design.args j.n) arg]
    exact Control.with_result _ _
  obtain ⟨⟨_,oldReady⟩,⟨_,newReady⟩,inReq,pay⟩ := dualVote act live approval
  have ink : (j.data x T).core.val.color = (j.U.Tr arg).1.core.val.color := by
    have cast (v : Time) (y : ℤ) (inside : v ∈ Set.Icc (seedAt j.s c) D) (mem : belonging j.A o y v) :
        (j.data y v).core.val.color = (j.U.Tr arg).1.core.val.color := by
      obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) mem
      exact cast_hue a j (span.strip.rows v inside) (partialHue a j span.toReceiverSpan inside) on act ⟨keep,oldReady⟩ live
    rcases le_or_gt T D with upto|past
    · exact cast T x ⟨le_self_add.trans ((seed_date cost).le.trans since),upto⟩ here
    obtain ⟨fee,b,pay⟩ := full past
    apply toSignal (g:=g) (j:=j) (Stage.SingleFlag.localEcho j.s) stamp cost b pay fee
      since dry next arg rfl keep live here late
    exact fun t y int mem _ => cast t y int mem
  have hue := ink.symm.trans badge
  have sameHue := (act.live_hue ⟨keep,oldReady⟩ live).symm.trans hue
  refine ⟨⟨keep,oldReady,inReq,sameHue⟩,live,?_⟩
  intro w out
  change w.2.1.kind ≠ .vac ∧ w.2.1.kind ≠ .latent ∧ (w.2.1.req bit).on = true ∧
    w.2.1.core.val.color = _
  rw [out]
  exact ⟨live,newReady,pay,hue⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
