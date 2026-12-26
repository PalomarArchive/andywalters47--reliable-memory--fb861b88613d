module

public import Gacs.Paper.Frontier.LiftWarm

/-! §19.13. Two ages per pitch suffice to send the leftmost
color. Calls may repeat or be staggered. Only the old relay
value of the adjacent live digit is used, and the clocks may
differ by one age. Every prior relay value may be arbitrary. -/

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

/-- Sample a pitch at the end of each warm age. A left input
can be from any such sample at age k−1 through k+1. A
repeated call may be represented by another witness at k. -/
structure Lane (s : Level) (b : Bool) where
  seen : ℕ → ℕ → Thread → Prop
  call : ∀ i < s.Q, ∀ k < 2*s.Q, ∀ m, seen i (k+1) m →
    ∃ (x : Ten.Input View) (cfg : Live.Config) (cross advance : Bool),
      x.center.head.germ = true ∧ x.center.head.member = false ∧ x.center.head.addr = i ∧
      (s.process ≤ x.center.head.age ∧ x.center.head.age < s.growing) ∧
      Rain.due ⟨s,x.center.head.addr,cfg.setup⟩ x.center.head = false ∧
      finalCall ⟨s,x.center.head.addr,cfg.setup⟩ (x.center.head.age-s.process) ∧
      (x.center.head.age-s.process)%cycle ⟨s,x.center.head.addr,cfg.setup⟩ = k ∧
      (i = 0 → x.center.color = b) ∧
      (0 < i → (x.side false).head.live = true ∧ ∃ j, k ≤ j+1 ∧ j ≤ k+1 ∧
        seen (i-1) j (x.side false).old.narrow) ∧
      m = (issueWith Emergence.program s cfg x cross advance).mail.narrow

namespace Lane
variable (row : Lane s b)

theorem stable (i : ℕ) (hi : i < s.Q) {k : ℕ} (left : 2*i < k) (cap : k ≤ 2*s.Q)
    {m : Thread} (visible : row.seen i k m) :
    m Systematic.relay = b ∧ m Header.prepared = LiftDigits.bit s.next i b := by
  induction i generalizing k m
  all_goals
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨x,cfg,c,a,g,solo,adr,job,free,run,date,src,old,rfl⟩ :=
        row.call _ hi k (by omega) _ visible
      have got := active cfg c a _ g solo adr hi job free run (by unfold warm;rw [date];omega)
      suffices e : input x x.center.head.addr.toNat = b by
        rw [adr,Int.toNat_natCast] at e
        exact ⟨got.1.trans e,got.2.trans (congrArg _ e)⟩
      rw [adr,Int.toNat_natCast]
      first
      | exact src rfl
      | rename_i i ih
        obtain ⟨on,t,l,r,p⟩ := old (Nat.succ_pos _)
        simp only [input,Nat.succ_ne_zero,ite_false,on,ite_true]
        exact (ih (by omega) (by omega) (by omega) p).1

end Lane
end
end Gacs.Paper.Frontier.Start.LiftSlot
