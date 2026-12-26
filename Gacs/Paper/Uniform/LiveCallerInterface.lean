module

public import Gacs.Paper.Uniform.LiveCallerSeal

/-! §19.11. Isolate all local nonshared stores from a single call of the installed program. Arbitrary prior ballots are allowed, including Wipe. The scalar input is read from the old address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last
variable {i : ℕ} {j : Fin 3} {b : Bool}
variable {d : Control.D s} {mem : Memory} {thread : Thread}

def reads (q : Control.D s) : Visit := ⟨s,q.core.val.addr.val,305⟩

def issued (q : Control.D s) (m : Memory) (width : ℕ) :=
  (reads q).issue width (face q m.fresh) m.votes.order

/-- The one-call service outside the protection window. Inside the window the narrow rail is the protected arm and this says nothing. -/
def provides (q : Control.D s) (m : Memory) (new : Thread) :=
  ¬(Protection.begin (reads q) ≤ q.core.val.age.val ∧
    q.core.val.age.val < Protection.endAt (reads q)) → s.compute ≤ q.core.val.age.val →
  ∀ k < Slot.boxes, sharedSlot k = false → ∀ a, Local a →
    (∀ aux, driver (issued q m aux) k a) → new k = old m.narrow k a

theorem literal {l : ℕ} (cfg : Live.Config) (q : Ten.Input (Live.Cell s l)) (setup : cfg.setup = 305)
    (back : ∀ k < Ribbon.count,
      thread k = (Live.switchWith Recover.Receiver.program cfg q).effect.mail.narrow k) :
    provides q.center.raw.2 q.center.scalar thread := by
  intro out late k pos own a local' drives
  have out' : ¬(Protection.begin (⟨s,(looks q).center.head.addr,cfg.setup⟩ : Visit) ≤
      (looks q).center.head.age ∧ (looks q).center.head.age <
        Protection.endAt (⟨s,(looks q).center.head.addr,cfg.setup⟩ : Visit)) := by
    rw [setup]; exact out
  have bounded : k < Ribbon.count := by
    unfold Ribbon.count;unfold Slot.boxes at pos;omega
  have h : selected s cfg (looks q) = issued q.center.raw.2 q.center.scalar cfg.upperUtility := by
    unfold selected;rw [setup];rfl
  rw [back k bounded,reply]
  exact call cfg s (looks q) _ _ out' pos own local' (h ▸ drives _) (.inr late)

theorem task (live : d.kind = .member)
    (day : s.process+(reads d).refreshCost ≤ d.core.val.age.val)
    (ok : mem.votes.order%4 ≠ 1)
    (width : ℕ) (lim : d.core.val.age.val < s.growing) :
    issued d mem width = (reads d).after (symbol s width mem.votes.order)
      (d.core.val.age.val - s.process - (reads d).refreshCost) := by
  have member : (face d mem.fresh).member = true := decide_eq_true live
  have germ : (face d mem.fresh).germ = false :=
    decide_eq_false (show d.kind ≠ .germ by rw [live];decide)
  let x := face d mem.fresh
  let w := reads d
  have due : w.s.process ≤ x.age ∧ x.age < w.s.growing := ⟨le_self_add.trans day,lim⟩
  have gone : ¬ x.age-w.s.process < w.refreshCost := by
    change ¬ d.core.val.age.val-s.process < (reads d).refreshCost;omega
  rw [issued,Visit.issue,ite_eq_left due,Visit.proc]
  simp only [member,germ,Bool.false_and,Bool.false_eq_true,ite_false,Bool.not_true,
    beq_iff_eq,ok]
  rw [ite_eq_right gone]; rfl

theorem rest (live : d.kind = .member) (width : ℕ) (late : s.growing ≤ d.core.val.age.val) :
    issued d mem width = blank := by
  have no : (clock s d.core.val.age.val).computing = false :=
    decide_eq_false (by have := stages s;omega)
  have m : (face d mem.fresh).member = true := decide_eq_true live
  unfold issued
  rw [Visit.issue,ite_eq_right (fun g => late.not_gt g.2),ite_eq_left m,Visit.compute]
  have c : (clock (reads d).s (face d mem.fresh).age).computing = false := no
  rw [c]; rfl

end Last

end
end Gacs.Paper.Uniform.Live.Caller

