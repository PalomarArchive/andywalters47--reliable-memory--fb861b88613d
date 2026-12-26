module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.LiftSource

/-! §19.13. The actual issued color operation starts with the
two-length relay. The Visit clock supplies the preparation call.
Neither the prior tape nor the decision track has a precondition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open Live.Recover
variable {v : Visit} {z : ℕ} {x : Ten.Input View}

def warm (s : Level) (r : ℕ) := r < 2*s.Q

theorem firstPins (o : Orders) (x : Ten.Input View) (i z : ℕ)
    (fit : i < s.Q) (early : warm s z) :
    let a := firing o x (Emergence.program (tag s i z)).narrow
    a Systematic.relay = input x i ∧
    a Header.prepared = LiftDigits.bit s.next i (input x i) := by
  have run : (Emergence.program (tag s i z)).narrow = Emergence.start (tag s i z) := by
    have id : HomeBand.localNeed (tag s i z) = tag s i z := by
      have h : HomeBand.position s i = i := by
        unfold HomeBand.position
        rw [show ((i:ℤ)+2*(s.Q:ℤ)).toNat = 2*s.Q+i by omega, Nat.mul_comm 2 s.Q, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt fit]
      unfold HomeBand.localNeed
      simp only [tag,h]
    rw [show (Emergence.program (tag s i z)).narrow = HomeBand.write (tag s i z) from
      Emergence.inside s i z,HomeBand.write,id,Emergence.encode,Parity.Syntax.execute]
    exact ite_eq_left early
  rw [run];exact prep _ _ _ _

theorem active (cfg : Live.Config) (cross advance : Bool) (j : ℕ)
    (germ : x.center.head.germ = true) (solo : x.center.head.member = false)
    (addr : x.center.head.addr = j) (hit : j < s.Q)
    (job : s.process ≤ x.center.head.age ∧ x.center.head.age < s.growing)
    (free : Rain.due ⟨s,x.center.head.addr,cfg.setup⟩ x.center.head = false)
    (lastCall : finalCall ⟨s,x.center.head.addr,cfg.setup⟩ (x.center.head.age-s.process))
    (first : warm s ((x.center.head.age-s.process)%cycle ⟨s,x.center.head.addr,cfg.setup⟩)) :
    let a := (issueWith Emergence.program s cfg x cross advance).mail.narrow
    a Systematic.relay = input x j ∧
    a Header.prepared = LiftDigits.bit s.next j (input x j) := by
  let v : Visit := ⟨s,x.center.head.addr,cfg.setup⟩
  let d := x.center.head.age - s.process
  let q := v.issue cfg.upperUtility x.center.head x.center.old.votes.order
  have inside : 0 ≤ x.center.head.addr ∧ x.center.head.addr < s.Q := by omega
  have step : q.pending = some (tag s j (d%cycle v)) := by
    unfold q
    rw [Visit.issue,ite_eq_left job,Visit.proc,ite_eq_left (by
      rw [germ,decide_eq_true inside];rfl)]
    rw [Rain.mark,ite_eq_right (by rw [show Rain.due v x.center.head = false from free];decide),labelCall _ lastCall]
    change some (label v (d%cycle v)) = _
    unfold label tag
    congr 2
  let base := send s cfg.mode (ports x View.card) {}
  let moves := if cfg.mode == .guarded then Gacs.Paper.Uniform.Live.Deck23.stage s x else if x.center.head.member then
    getBoth s cfg.mode x.center.head.age x.center.old.latch (arrival s cfg.mode (ports x View.card)) base
    else base
  let sub := carrying s x q.leg (q.assign moves) advance
  let endOps := if x.center.head.member then Live.hold s x.center.head.age sub.2 else sub.2
  let o := if cross && x.center.head.member then Live.finish endOps else endOps
  let a := weave x (Live.visible (narrowRow o ((q.pending.map Emergence.program).getD {}) q.pending)
    (fun d => (x.side d).head.live))
  have plain : (issueWith Emergence.program s cfg x cross advance).mail.narrow = a := by
    rw [Gacs.Paper.Uniform.Live.Deck23.issue_none _ _ _ _ _ _ _ solo]
    dsimp only [rawIssue]
    rw [Protection.absent solo]
  dsimp only
  rw [plain]
  unfold a
  rw [step]
  exact firstPins o x j _ hit first

end
end Gacs.Paper.Frontier.Start.LiftSlot
