module

public import Gacs.Paper.Uniform.LiveReaderQuiet
public import Gacs.Paper.Frontier.WorkBandControlPins

/-! §19.5. Only the two protected adjacency destinations of the previous input argument are retained. The decoder owns neither destination. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Systematic

variable {v : Live.Visit} {i j t n b k r : ℕ} {s : Level} {u : Need} {c : Live.Clock}


/-- After this side's 347Q slot, any subsequent adjacency job is on
the other side. The parity and corrected programs then agree at k. -/
def avoids (q : Live.Task) (k : ℕ) :=
  ∀ w, q.pending = some w → ∀ d, w.scope = Scope.adjacent d →
    k ≠ Live.Ribbon.arg d ∧ k ≠ Systematic.pin w.output

theorem terminalPair (op : Warp.ordinary (v.compute c)) (pos : Wave.inside v.s v.addr)
    (ok : Height.Scale v.s.plan r) (layout : v.s.plan.h = 129) (room : Ribbon.Room v.s r)
    (hk : Systematic.watch k) (hi : 128 ≤ k) (miss : avoids (v.compute c) k) :
    Warp.matching (Warp.matrix (v.compute c) Receiver.program)
      (Warp.matrix (v.compute c) Systematic.wires) k := by
  unfold Warp.matrix
  cases eq : (v.compute c).pending with
  | none => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | some w =>
    have old := Warp.matchingAt op pos ok hk w eq
    change Warp.matching (Receiver.program w) _ _
    refine ⟨old.1,?_⟩
    by_cases go : Receiver.pending w
    · obtain ⟨l,a,o⟩ := everyCompute v c w eq go
      have own : Height.Scale w.level.plan r := l.symm ▸ ok
      have lay : w.level.plan.h = 129 := l.symm ▸ layout
      have fit : Ribbon.Room w.level r := l.symm ▸ room
      have site : w.addr.toNat < w.level.Q := by rw [a,l]; unfold Wave.inside at pos; omega
      have clean := Ribbon.launchSafe own lay fit go.2.2.1 (Receiver.below go.2.2.2)
        w.age _ site
      have away : (Receiver.program w).narrow.action k = .keep := by
        change (Receiver.narrow w).action k = _
        rw [Receiver.narrow,ite_eq_left go]
        by_contra bad
        have e := (clean.2 k bad).1
        unfold Pulse.own at e;omega
      have move : (Receiver.program w).narrow.move k = none := by
        change (Receiver.narrow w).move k = _
        rw [Receiver.narrow,ite_eq_left go]
        exact clean.1.2.2 _
      have miss : k ≠ Systematic.pin w.output := by
        rw [o];change k ≠ 2*w.output.slot
        have := go.2.2.2;omega
      change Warp.sibling _ (wires w).narrow _
      rw [wires]
      simp only [go.1,ite_eq_right (by decide : (0:ℕ) ≠ 6)]
      simp [Warp.sibling,away,move,Systematic.direct,Orders.act,miss]
    change Warp.sibling (Receiver.narrow w) (wires w).narrow k
    rw [Receiver.narrow,ite_eq_right go,ite_eq_right (Receiver.computeScope v c w eq)]
    by_cases adj : ∃ d, w.scope = Scope.adjacent d
    · obtain ⟨d,he⟩ := adj
      obtain ⟨_,ns⟩ := miss w eq d he
      cases d <;> simp [Warp.sibling,RelayVote.direct,he,Scope.number,
        wires,RelayVote.write,Orders.act,Systematic.direct,ns]
    have t : w.scope.number ≠ 3 ∧ w.scope.number ≠ 4 := by
      cases h : w.scope with
      | adjacent d => exact (adj ⟨_,h⟩).elim
      | payload d => cases d <;> decide
      | _ => decide
    rw [RelayVote.direct,ite_eq_right t.1,ite_eq_right t.2]
    exact old.2

end
end Gacs.Paper.Frontier.WorkBand.Loading
