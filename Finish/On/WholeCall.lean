module

public import Gacs.Paper.S17.WholeCall
public import Finish.RowOn
public import Gacs.Paper.Gap15.ClockCohortWrite
public import Gacs.Paper.Control.Donor

/-! CLAUDE_1, 23 December 2026. WholeCall with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen

def innerPortsOn (i : Ten.Input (Control.S s)) := serene (Control.cells i).center ∧ ∀ r,
    endCell r (Control.cells i).center.toHead ∨
    (Thirteen.paired (Control.cells i) r ∧ (i.side r).2.kind = .member ∧
      commonOn (Control.cells i).center ((Control.cells i).side r) ∧
      serene ((Control.cells i).side r))

/-- The outward port of a full colony is covered even without a peer.
On each other side the sibling is present and satisfies Purge. -/
theorem covered_callOn {i : Ten.Input (Control.S s)} (m : i.center.2.kind = .member)
    (links : innerPortsOn i) : ¬Control.charged i := by
  rintro (q|⟨r,q⟩|⟨r,q,d,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|timeout)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · rcases links.2 r with endc|ok
    · exact Control.purge_member _ m d (Or.inl ⟨m,endc⟩)
    exact q ⟨ok.1,fun _ => ok.2.1⟩
  · rcases links.2 r with endc|ok
    · exact q.2.2 (Or.inl ⟨m,endc⟩)
    exact q.2.1 ok.1
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  exact (timeout.1.2.1 m).elim

/-- At age zero the farther member is also at zero.
A downward correction would see a negative signed jump on that side. -/
theorem no_reverseOn {i : Ten.Input (Control.S s)} (links : innerPortsOn i)
    (start : (Control.cells i).center.age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,m,h⟩ := outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have eq : (Control.cells i).center.age = ((Control.cells i).side r).age := by
    apply on_injective
    rcases ((links.2 r).resolve_left m).2.2.1 with ⟨_,l,_⟩|⟨b,_⟩
    · omega
    exact False.elim (lt_asymm h b)
  rw [jump,(offset_zero _ _).mpr eq,signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega

theorem innerPortsOn.cut {i : Ten.Input (Control.S s)} (links : innerPortsOn i) : cutPorts i :=
  fun r => (links.2 r).imp id fun g => ⟨g.1,g.2.1⟩

/-- In a late window no mark reaches the center of a covered call. -/
theorem innerPortsOn.kept {i : Ten.Input (Control.S s)} (links : innerPortsOn i) :
    Shift.back = 0 ∨ (Shift.late s ∧ (Control.cells i).center.doomed = false ∧
      Control.keepDoom i = false) := by
  rcases links.1 with stored|⟨late,off⟩
  · exact .inl stored
  by_cases plain : Shift.back = 0
  · exact .inl plain
  refine .inr ⟨late,off,Control.same_neighbors i false off fun r port => ?_⟩
  rcases links.2 r with endc|g
  · exact (port.1.2 endc).elim
  exact (g.2.2.2.resolve_left plain).2

theorem process_inside (s : Level) : s.process < s.U := by
  have := (stages s).2
  omega

/-- A covered member stays a member before the last reading, and in a late window it also stays unmarked. -/
theorem covered_stays {i : Ten.Input (Control.S s)} {z : Control.D s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member) (links : innerPortsOn i)
    (early : (Control.cells i).center.age.on < s.U-1) :
    z.kind = .member ∧ serene z.core.val := by
  rcases links.kept with stored|⟨late,off,kept⟩
  · have l : i.center.2.kind.live := by rw [m]; trivial
    have no : ¬Control.ending i := fun k => early.ne (by
      rw [on_mod,stored,Nat.add_zero,Nat.mod_eq_of_lt (Fin.isLt _)]; exact k.1)
    refine ⟨?_,.inl stored⟩
    rw [e.kind,Control.change,ite_eq_right l.1,ite_eq_right l.2,
      Control.living,Control.timerOut,ite_eq_right (covered_callOn m links)]
    dsimp only
    rw [ite_eq_right no]
    exact m
  have q := survives_cut e m links.cut off kept (late_open late (process_inside s) early)
  exact ⟨q.1,.inr ⟨late,q.2⟩⟩

/-- Before terminal age each physical member retains its role and meets
the ordinary upper age bound. This includes both outward endpoints. -/
theorem whole_writeOn {p : Design} {d : ℝ} (j : Stage p d)
    {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member) (links : innerPortsOn i)
    (early : (Control.cells i).center.age.on < j.s.U-1) :
    z.kind = .member ∧ z.repair.age.on ≤ (Control.cells i).center.age.on + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  have k : z.kind = .member := (covered_stays e m links early).1
  refine ⟨k,?_⟩
  rcases on_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset (x:=z.repair.age.shown) (y:=(Control.cells i).center.age.shown) rev.2 rev.1).2
  rw [shown_offset] at wrong
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,f⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        split at wrong
        · rw [adjusted,no_reverseOn links rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  rw [f] at age
  change z.repair.age = Control.zeroAge j.s at age
  have one := (cut_offset (x:=(Control.cells i).center.age) (y:=Control.zeroAge j.s) cut.1 rfl).1
  rw [age] at wrong
  exact False.elim (by have := one.symm.trans wrong; revert this; decide)

end Stage

end
end Gacs.Paper.Frontier

