module

public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveScalarRails

/-! §19.11. Process writes at Hold, the marked continuation, the decoded result and the original random operand. The scratch and vote banks are deliberately excluded from this local comparison. The comparison holds outside the protection window; inside it the arm alone writes the narrow rail (`armed`). -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def core (k : ℕ) := k = 8 ∨ k = 108 ∨ k = 50 ∨ k = 110

theorem tested (u : core k) : Proc.test k := by
  rcases u with rfl|rfl|rfl|rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl rfl)

def selectedRow (q : Task) (f : Need → Rows) :=
  (q.pending.map fun u => scalarJob u (f u).narrow).getD {}

theorem observed (v : Literal p m) (y : Wave.Triple s) (u : ℕ)
    (pos : Wave.inside s.next i) (ok : Height.Scale s.plan r) (t : core k) :
    Warp.sibling (selectedRow (workJob v y i u) Syntax.program)
      (selectedRow (workJob v y i u) wires) k := by
  rcases issued v y i u with q|⟨j,z,_,e⟩
  · unfold selectedRow
    cases w : (workJob v y i u).pending with
    | none => exact ⟨rfl,rfl⟩
    | some a =>
      simp only [Option.map_some,Option.getD_some,(q a w).1]
      exact ⟨rfl,rfl⟩
  let w := visitAt p s i
  let U := Need.mk s.next i z .complement false (whole resultSlot) (whole (Slot.vote j.val))
  have off : Warp.away k (Slot.vote j.val) := by
    unfold Warp.away;rcases t with rfl|rfl|rfl|rfl <;> fin_cases j <;> decide
  have br := encoder w (whole resultSlot) .complement (Slot.vote j.val) z pos ok
    (.inl rfl) (Or.inl (by unfold Slot.vote;omega)) off U rfl
  have d : k ≠ 2*Slot.vote j.val := off.2.2.1
  have b : clearAt (scalarJob U (wires U).narrow) k := by
    change clearAt (({} : Orders).act (2*Slot.vote j.val) (.copy (none,50))) _
    exact ⟨rfl,rfl,by simp only [Orders.act,ite_eq_right d]⟩
  rw [e]
  exact ⟨br.2.1.trans b.2.1.symm,br.2.2.trans b.2.2.symm⟩

theorem selected (z : Sample) :
    Access.narrowOps p z = selectedRow (Access.job p z) p.codec := by
  unfold Access.narrowOps Access.codecRows Access.pending selectedRow
  cases (Access.job p z).pending <;> rfl

theorem row (o : Orders) (q : Task) :
    narrowRow o ((q.pending.map wires).getD {}) q.pending =
      Live.merge (mirror o) (selectedRow q wires) := by
  unfold narrowRow selectedRow
  cases q.pending <;> rfl

theorem physical {z : Sample} (q : Access.cut z = false)
    (late : z.s.process ≤ (current z).head.age)
    (out : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)))
    (g : Warp.sibling (selectedRow (Access.job p z) p.codec) (selectedRow (Access.job p z) wires) k) :
    (p.call z).effect.mail.narrow k =
      Proc.run (Access.job p z) (adv z) z.s (Live.looks (Access.input z))
        (Access.initialOps p.mode z) (Access.sees z) k := by
  have off : (clock z.s (current z).head.age).closing = false := decide_eq_false (by omega)
  rw [Access.wovenAll (Access.cold_done late),Protection.outside out,Access.endingOps,q,Bool.false_and,Proc.run]
  simp only [Live.hold,off,Bool.false_eq_true,ite_false,ite_self,selected,row]
  have eq := Warp.merged g (mirror (Access.carry p z))
  change weave _ (Live.visible (Live.merge (mirror (Access.carry p z)) _) _) k =
    weave _ (Live.visible (Live.merge (mirror (Access.carry p z)) _) _) k
  simp only [weave,Live.visible,eq.1,eq.2]
  rfl

/-- Inside its window the protected arm alone writes the narrow rail of a member. -/
theorem armed {z : Sample} (member : (current z).head.member = true)
    (on : Protection.begin (Access.visit p z) ≤ (current z).head.age)
    (off : (current z).head.age < Protection.endAt (Access.visit p z)) :
    (p.call z).effect.mail.narrow =
      weave (Live.looks (Access.input z)) (Live.visible
        (Protection.branch (Frontier.Binary.width z.s.next + utility z.s.next) p.codec
          (Access.visit p z) ((current z).head.age - Protection.begin (Access.visit p z)))
        (Access.sees z)) := by
  rw [Access.wovenAll (Access.cold_begun on),Protection.route,ite_eq_left (by
    rw [member,Bool.true_and,decide_eq_true_eq]
    exact ⟨on,off⟩)]


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

