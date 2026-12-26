module

public import Gacs.Paper.Frontier.RowRails
public import Gacs.Paper.Frontier.RelayOperand
public import Gacs.Paper.Frontier.RelayPhysical

/-! CLAUDE_1, 23 December 2026. §19.3. One physical read of a member during Compute acts on a voted rail by the
order its calendar issues. After the idle quarter that order is to keep, on every passage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Caller.Field WorkBand.Cycle WorkBand.Cycle.Legal

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi u t : Time} {pivot i k : ℕ}
    {r : Fin 3}

set_option maxHeartbeats 900000 in
theorem rowCall (p : Passage j o lo hi pivot r) (on : i < j.s.Q) (lower : lo < u) (upper : t ≤ hi)
    (act : PhysicalRead j.A (point j o i) u t) (past : j.s.compute ≤ heightAt j o i u)
    (future : heightAt j o i u + 1 < j.s.process) (own : Pulse.own k) {cmd : Act}
    (ops : sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j o i u))) k cmd) :
    ∃ I : Ten.Input View, aligned a j I o i u ∧
      Caller.Field.pin a j k (atPitch a j o t i) =
        actBit (visibleRead I) (Caller.Field.pin a j k (atPitch a j o u i)) cmd := by
  have before := act.before.le
  have tm : u ∈ Set.Icc lo hi := ⟨lower.le,before.trans upper⟩
  have body := (p.strip.rows _ tm).2.2 _ on
  have kept : (j.cell (j.h (point j o i) t)).2.kind = .member :=
    ((p.strip.rows _ ⟨lower.le.trans before,upper⟩).2.2 _ on).2
  obtain ⟨aux,adv,I,⟨head,old⟩,side,effect⟩ :=
    fromLine a j act kept (Ballot.notCut p.strip on p.time _ tm)
  have mem : I.center.head.member = true := by rw [head];exact decide_eq_true body.2
  have coord : I.center.head.addr = ↑i := by rw [head];exact Caller.pitch a j (p.strip.rows _ tm) on
  have tick : I.center.head.age = heightAt j o i u := by rw [head];rfl
  have tap : k < Live.Ribbon.count := by
    have := Pulse.bound own;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  have step := assigned (s:=j.s) I adv aux mem (by rw [tick];exact past) (by rw [tick];exact future) own
    (cmd:=cmd) (by rw [coord,tick];exact ops)
  refine ⟨I,capture a j p on tm old side,?_⟩
  refine (effect k tap).trans (step.trans ?_)
  rw [old]
  rfl

theorem rowKept (p : Passage j o lo hi pivot r) (on : i < j.s.Q) (lower : lo < u) (upper : t ≤ hi)
    (act : PhysicalRead j.A (point j o i) u t) (past : enter j.s ≤ heightAt j o i u)
    (future : heightAt j o i u + 1 < j.s.process) (mark : OnRow k) :
    Caller.Field.pin a j k (atPitch a j o t i) = Caller.Field.pin a j k (atPitch a j o u i) := by
  have own : Pulse.own k := by unfold OnRow at mark;unfold Pulse.own;omega
  obtain ⟨_,_,eq⟩ := rowCall a j p on lower upper act (le_self_add.trans past) future own
    (rowAfter mark on a.scale past)
  exact eq

/-- The voted row is the same at any two dates of one passage between the idle quarter and Process. -/
theorem rowFromJob {h : ℕ} (b : Passage j o lo hi pivot r) (on : i < j.s.Q) (mark : OnRow k)
    (early : heightAt j o i lo + 7000 < h) (after : enter j.s ≤ h)
    (start : lo ≤ t) (order : t ≤ u) (before : u ≤ hi) (rise : h ≤ heightAt j o i t)
    (cap : heightAt j o i u + 1 < j.s.process) :
    Caller.Field.pin a j k (atPitch a j o u i) = Caller.Field.pin a j k (atPitch a j o t i) := by
  let x := point j o i
  let read := Caller.Field.pin a j k
  have warm : EarlyStrip.margin j lo < t := by
    by_contra! near
    have lim := b.drift (k:=2820) on le_rfl start (order.trans before)
      (by rw [Nat.cast_ofNat];exact near)
    omega
  have alive := b.run on
  have life : MemberRun j.A x t u := ⟨j.ground,order,
    fun k h => alive.live _ ⟨start.trans h.1,h.2.trans before⟩,
    fun k h => alive.tests _ ⟨start.trans h.1,h.2.trans before⟩⟩
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x order
  have each (h : ℕ) (bound : h ≤ grid.n) :
      read (j.h x (grid.date h)) = read (j.h x t) := by
    induction h with
    | zero => rw [grid.first]
    | succ h ih =>
      have prev := Nat.le_of_succ_le bound
      apply Eq.trans _ (ih prev)
      by_cases stay : j.h x (grid.date (h+1)) = j.h x (grid.date h)
      · rw [stay]
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) grid life bound stay
      have lo' := (grid.point prev).1
      have top := (grid.point bound).2.1.trans before
      have e : heightAt j o i w = heightAt j o i (grid.date h) :=
        congrArg (fun z => (j.A.F z).age.val) eq
      have late := (rise.trans (b.strip.monotone on warm.le lo' ((grid.point prev).2.1.trans before))).trans_eq e.symm
      have under : heightAt j o i w ≤ heightAt j o i u :=
        e.trans_le (b.strip.monotone on (warm.le.trans lo') (grid.point prev).2.1 before)
      have begin' : lo < w := by
        by_contra! bad
        have same := act.held lo bad ((start.trans lo').trans_lt
          (grid.strict _ _ (Nat.lt_succ_self h) bound))
        have initial : heightAt j o i lo = heightAt j o i w :=
          congrArg (fun z => (j.A.F z).age.val) same
        have xx := early
        omega
      exact (rowKept a j b on begin' top act (after.trans late) (by omega) mark).trans (congrArg read eq)
  have finish := each _ le_rfl
  rw [grid.last] at finish
  exact finish

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
