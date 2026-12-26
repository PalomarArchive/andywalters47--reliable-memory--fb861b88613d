module

public import Gacs.Paper.Frontier.RainGlassSpanGoal

/-! Follow the physical value from the joint print date through the nonmember to member transition and all early calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

theorem relay : RelayGoal := by
  intro g K a δ j x w h path former top d
  obtain ⟨bound,live,seen,young⟩ := path
  let bar := Rain.base j.s + 8000*j.s.Q
  let rail := fun z : j.L.S => (Caller.bank a.frame j.n z).narrow (Slot.box Slot.util d)
  let I := fun z : j.L.S => rail z = rail (j.h x w) ∧
    ((j.cell z).2.kind ≠ .member → bar ≤ (j.cell z).2.core.val.age.val)
  have init : I (j.h x w) := ⟨rfl,fun _ => top⟩
  suffices final : I (j.h x h) from final.1
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite bound init lost
  obtain ⟨u,act⟩ := Splice.capture (a:=w) j x (fun v l => live v ⟨l.1,l.2.trans finish⟩)
    (seen _ ⟨after,finish⟩) after fired
  have late := max_lt after act.before
  have eq : j.h x (max w u) = j.h x u := act.held _ (le_max_right _ _) late
  have old : I (j.h x u) := eq ▸ good _ (le_max_left _ _) late
  have used : (j.data x u).kind.live := by
    have prior := live _ ⟨le_max_left _ _,late.le.trans finish⟩
    change (j.cell (j.h x _)).2.kind.live at prior
    rwa [eq] at prior
  have new := live _ ⟨after.le,finish⟩
  have age : (j.data x u).kind = .member → posAge j x u < j.s.compute := by
    have prev := young _ ⟨le_max_left _ _,late.le.trans finish⟩
    change (j.cell (j.h x _)).2.kind = .member →
      (j.cell (j.h x _)).2.core.val.age.val < _ at prev
    rwa [eq] at prev
  have ok : ((j.data x u).kind ≠ .member ∧ bar ≤ posAge j x u) ∨
      ((j.data x u).kind = .member ∧ posAge j x u < j.s.compute) := by
    by_cases m : (j.data x u).kind = .member
    · exact Or.inr ⟨m,age m⟩
    exact Or.inl ⟨m,old.2 m⟩
  refine fail ⟨(retain a j act new ok d).trans old.1,?_⟩
  intro endKind
  have funds := Gap15.affordable (s:=j.s) (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have before : (j.data x u).kind ≠ .member := by
    have step := Table.vertical act.called used new
    rcases (j.table funds).switch _ _ step with same|cut
    · exact fun e => endKind (same.1.symm.trans e)
    have k := (finish_survives cut new).2.2.2.2.resolve_left endKind
    exact fun e => endKind (k.symm.trans e)
  exact (old.2 before).trans (Splice.debit (j.physical _ _ _ act.called) used new before endKind).1

end
end Gacs.Paper.Frontier.Cradle.Glass

