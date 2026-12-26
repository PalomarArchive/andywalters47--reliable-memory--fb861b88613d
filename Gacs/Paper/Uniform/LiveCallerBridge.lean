module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCallerPanel

/-! §19.11. Pass to the four observed bits of an actual call. Mail,
auxiliary capacity, branch arguments and physical direction of advancement
are unrestricted. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace Panel
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
open Systematic.ReadBack
variable (w : Visit) {a b : ℕ} (c : Command w.s a b) (update : Bool) (t : ℕ)
variable {k r : ℕ}

theorem reserved (s : Level) (q : Ten.Input Card) :
    Proc.spares (Gacs.Paper.Uniform.Live.Deck23.lanesOf s q {}) := by
  intro k h
  have c : own k := by unfold Proc.saved at h;unfold own;omega
  have w := link s q c
  exact Prod.ext w.2.1 w.2.2

private theorem same (o : Orders) (q : Task) (u : Bool → Bool)
    (g : Warp.sibling (Scalar.selectedRow q Recover.Receiver.program) (Scalar.selectedRow q wires) k) :
    weave i (visible (narrowRow o ((q.pending.map Recover.Receiver.program).getD {}) q.pending) u) k =
      weave i (visible (narrowRow o ((q.pending.map wires).getD {}) q.pending) u) k := by
  have e : narrowRow o ((q.pending.map Recover.Receiver.program).getD {}) q.pending =
      Live.merge (Live.mirror o) (Scalar.selectedRow q Recover.Receiver.program) := by
    unfold narrowRow Scalar.selectedRow
    cases q.pending <;> rfl
  have h := Warp.merged g (Live.mirror o)
  rw [e,Scalar.row]
  simp only [weave,visible,h.1,h.2]
  rfl

theorem execute (q : Ten.Input View) (s : Level) (aux : ℕ) (adv : Bool)
    (member : q.center.head.member = true) (day : s.process ≤ q.center.head.age)
    (job : selected s ⟨.guarded,305,aux⟩ q = work w c update t)
    (out : ¬(Protection.begin (⟨s,q.center.head.addr,305⟩ : Visit) ≤ q.center.head.age ∧
      q.center.head.age < Protection.endAt (⟨s,q.center.head.addr,305⟩ : Visit)))
    (pos : Desk.Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (h : Scalar.core k) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false adv).mail.narrow k =
      Proc.effect (Proc.event w t) q.center.old.narrow k := by
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports q View.card) {}
  let u := fun j => (q.side j).head.live
  have hit := projection w c update t adv s q o u (reserved _ _) k (Scalar.tested h)
  have past : s.compute ≤ q.center.head.age := by have := stages s;omega
  have close : (clock s q.center.head.age).closing = false := decide_eq_false (by omega)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  unfold selected at job
  rw [job]
  simp only [member,ite_true,hold,close,Bool.false_and,Bool.false_eq_true,ite_false,
    show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ past,Protection.outside out]
  exact (same (i:=q) _ _ u (mirror w c update t pos ok h)).trans hit

end Panel

end
end Gacs.Paper.Uniform.Live.Caller

