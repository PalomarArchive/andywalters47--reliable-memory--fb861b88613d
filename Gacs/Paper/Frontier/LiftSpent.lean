module

public import Gacs.Paper.Frontier.LiftAfter

/-! §19.13. From the last parity call to Finish, the actual
germ schedule either issues no task or the inactive remainder
of the final color job. Neither has a utility write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Eleven Twelve Thirteen Gacs.Paper.Uniform Gacs.Paper.Uniform.Live
open Live.Recover
open scoped Classical
noncomputable section
variable {s : Level} {v : Visit} {z : ℕ} {i : Ten.Input View}

open Live.Parity
set_option maxRecDepth 3200
set_option maxHeartbeats 900000

def elapsed (v : Visit) := v.s.next.P * cycle v + 2*v.s.Q + 3*(shape v.s).duration

def leaves (q : Live.Task) :=
  q.leg = none ∧ q.assign = id ∧
    (q.pending.map (fun z => scalarJob z (Emergence.program z).narrow)).getD {} = {}

theorem idleLeaves : leaves Live.blank := ⟨rfl,rfl,rfl⟩

theorem unused (v : Visit) (r : ℕ) (late : 2*v.s.Q + 3*(shape v.s).duration ≤ r) :
    (Emergence.program (label v r)).narrow = {} := by
  rw [label,Emergence.inside,HomeBand.write,HomeBand.localNeed,Emergence.encode,Parity.Syntax.execute]
  change (if r < 2*v.s.Q then _ else
    if Parity.Syntax.stamp v.s.Q r % 3 = 1 ∧ Parity.Syntax.stamp v.s.Q r / 3 < (shape v.s).duration
    then _ else ({} : Orders)) = _
  simp only [ite_eq_right (by omega : ¬r < 2*v.s.Q)]
  exact ite_eq_right (by unfold Parity.Syntax.stamp;omega)

theorem remaining (v : Visit) (d : ℕ) (late : elapsed v ≤ d) :
    leaves (v.lift d) := by
  by_cases passed : limit v ≤ d
  · rw [blankAfter passed];exact idleLeaves
  have rest : d = (d - v.s.next.P * cycle v) + cycle v * v.s.next.P := by
    rw [Nat.mul_comm (cycle v)]
    unfold elapsed at late
    omega
  have small : d - v.s.next.P * cycle v < v.code := by unfold limit at passed;unfold elapsed at late;omega
  have less : d - v.s.next.P * cycle v < cycle v := small.trans_le (by unfold cycle;omega)
  have same : d % cycle v = d - v.s.next.P * cycle v := by
    conv => lhs;rw [rest,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]
  have ix : d / cycle v = v.s.next.P := by
    conv => lhs;rw [rest,Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt less),
      Nat.div_eq_of_lt less,zero_add]
  have off : ¬d / cycle v < v.s.next.P := ix.ge.not_gt
  have yes : (d / cycle v == v.s.next.P && decide (d % cycle v < v.code)) = true := by
    rw [ix,same,decide_eq_true small];simp
  have stop : 2*v.s.Q + 3*(shape v.s).duration ≤ d % cycle v := by
    unfold elapsed at late;omega
  unfold cycle at yes off stop
  rw [Visit.lift]
  rw [ite_eq_right off,ite_eq_left yes]
  exact ⟨rfl,rfl,unused v _ stop⟩

theorem inactive (cfg : Live.Config) (mem : i.center.head.member = false)
    (free : Rain.due ⟨s,i.center.head.addr,cfg.setup⟩ i.center.head = false)
    (late : s.process + elapsed ⟨s,i.center.head.addr,cfg.setup⟩ ≤ i.center.head.age) :
    leaves ((⟨s,i.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility
      i.center.head i.center.old.votes.order) := by
  rw [Visit.issue]
  split
  · rw [Visit.proc]
    simp only [mem,Bool.not_false,ite_true,Rain.mark,free,Bool.false_eq_true,ite_false]
    split
    · apply remaining;omega
    exact idleLeaves
  rw [mem];exact idleLeaves

end
end Gacs.Paper.Frontier.Start.LiftSlot
