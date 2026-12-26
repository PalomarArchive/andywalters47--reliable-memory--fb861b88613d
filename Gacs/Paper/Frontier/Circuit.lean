module

public import Gacs.Paper.Frontier.Layer
public import Gacs.Paper.Uniform.Decode

/-! §11.6 → §20. The actual instruction check against the fixed field serializer, §10 mask and §19 packet dispatcher. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Upper
variable (s : Level) (a : Sizes) (P : Nine.Rules) (F : Nine.Params)
abbrev sensed (i : Ten.Input (Raw s a)) := Fourteen.ports (alphabet s.next (aux s a)) i

/-- Unmasked execution ignores sleeping neighbors and masks
adjacency on hidden sides and absent centers. Program obligation. -/
def invisible := ∀ i, Ten.clean (alphabet s.next (aux s a)) i →
  command s a P F (sensed s a i) = command s a P F i

/-- Compute all control bits, accepting only the four new decision
bits as the variable writer. A projection cannot do this work. -/
def emit := ∀ i, Ten.clean (alphabet s.next (aux s a)) i →
  let c := (a.bus s).controlOf (command s a P F i)
  c = Binary.code (Control.put (Control.step s.next (select i)) (latch s.next c))

/-- When the new control is vacant, the output requests a
payload clear and writes a blank utility field. -/
def erase := ∀ i, Ten.clean (alphabet s.next (aux s a)) i →
  (Control.step s.next (select i)).kind = .vac →
    let c := command s a P F i
    (a.bus s).utilityOf c = (fun _ => false) ∧
      (a.bus s).tag c true = false ∧ (a.bus s).tag c false = true

/-- For every clean old triple, matching the control bits
and the two independent mask and reset obligations suffices
for the *full* straight-line plus packet transition. -/
theorem correct (ign : invisible s a P F) (h : emit s a P F) (e : erase s a P F)
    (i : Ten.Input (Raw s a)) (k : Ten.clean (alphabet s.next (aux s a)) i) :
    project s a (tr s a P F i) = send s a P F i := by
  let b := a.bus s
  let c := command s a P F i
  let p := bulk (alphabet s.next (aux s a)) (project s a) i
  let d := Control.step s.next (select i)
  let r := execute (b.command c) p
  have read : send s a P F (sensed s a i) = r := by
    rw [send,ign i k]
    exact congrArg (execute (b.command c))
      (bulk_ports (alphabet s.next (aux s a)) (project s a) i)
  have v : Control.update (select (sensed s a i)) = d := by
    rw [sensed,ports,←Control.step_eq]
  have made : tr s a P F i =
      (Control.put d (latch s.next (b.controlOf c)),
       if d.kind = .vac then (fun _ => false) else b.join (b.utilityOf r.1) r.2) := by
    change write s a P F (sensed s a i) = _
    rw [write,read,v]
    have g : b.controlOf r.1 = b.controlOf c := b.control_execute c p
    rw [g]
  rw [made]
  by_cases q : d.kind = .vac
  · rw [ite_eq_left q]
    obtain ⟨z,y,w⟩ := e i k q
    exact b.clear_project c p _ (h i k) z y w
  rw [ite_eq_right q]
  exact b.execute_project c p _ (h i k)

end Upper

end
end Gacs.Paper.Frontier
