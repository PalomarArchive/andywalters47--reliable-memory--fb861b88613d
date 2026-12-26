module

public import Recall22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shut
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Control
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {s : Level} {k : ℕ}

theorem step (j : MachineStage g) {i : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (f : Control.Follows i z)
    (mem : z.kind = .member) (flag : z.core.val.doomed = true)
    (close : j.s.U-2*j.s.Q < z.core.val.age.val) :
    i.center.2.kind = .member ∧ i.center.2.core.val.addr = z.core.val.addr ∧
      i.center.2.core.val.doomed = true ∧ (z.core.val.age.val ≤ i.center.2.core.val.age.val+1 ∨
        Fifteen.reverseCut i.center.2.core.val.age z.core.val.age) := by
  have occ : z.kind.live := by rw [mem]; trivial
  by_cases blank : i.center.2.kind = .vac
  · exact False.elim (Kind.noConfusion ((f.fresh blank occ.1).1.symm.trans mem))
  by_cases asleep : i.center.2.kind = .latent
  · exfalso
    have h := f.head occ.1
    have live : (change i).kind = .member := f.kind.symm.trans mem
    have each {w : Edit j.s} (l : Control.Wake i w) (m : w.kind = .member)
        (head : z.repair.toHead = w.core.val.toHead) :
        False := by
      cases l with
      | hold => exact False.elim (Kind.noConfusion (asleep.symm.trans m))
      | member d q _ _ =>
        have age := congrArg Head.age head
        change z.core.val.age = (i.side d).2.core.val.age at age
        have fate := congrArg Head.doomed head
        change z.core.val.doomed = (animate (cells i).center ((cells i).side d) .member (memberAddr i d q)).doomed at fate
        have given := animate_member _ _ (fate.symm.trans flag)
        have early : (i.side d).2.core.val.age.val ≤ j.s.growing := given.2
        rw [age] at close
        unfold Level.U Level.stop at close
        omega
      | expand d k addr _ v _ _ _ =>
        change k = .member at m
        rcases v with ⟨z,_⟩|⟨g,z,_⟩
        · exact False.elim (Kind.noConfusion (z.symm.trans m))
        cases g <;> exact False.elim (Kind.noConfusion (z.symm.trans m))
      | _ => cases m
    exact each (Control.change_latent i f.clean asleep) live h
  have life : i.center.2.kind.live := ⟨blank,asleep⟩
  have hd := f.head occ.1
  have fate := congrArg Head.doomed hd
  have mode := f.kind
  rcases (f.survivor life occ).2 with ⟨_,d⟩ | ⟨_,safe,d⟩
  · rw [d] at mode fate hd
    have orig : i.center.2.kind = .member := mode.symm.trans mem
    have age := ordinary_upper (j.unit_on f orig mem)
    refine ⟨orig,(congrArg Head.addr hd).symm,?_,age⟩
    change z.core.val.age.val ≤ (cells i).center.age.val+1 ∨
      Fifteen.reverseCut (cells i).center.age z.core.val.age at age
    have big : j.s.stop + 4*j.s.Q = j.s.U := rfl
    have bottom : j.s.process ≤ j.s.stop := by unfold Level.stop Level.growing;omega
    have q := (stages j.s).1
    have pos := (Seventeen.decision_room j.s).1
    unfold Fifteen.reverseCut at age
    have notNow : ¬Control.decision i := by
      rintro ⟨eq,_⟩
      omega
    have stopped : ¬doomPhase j.s (cells i).center.age.val := by
      unfold doomPhase
      omega
    change z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i at fate
    rw [ite_eq_right notNow] at fate
    exact (Control.retained i stopped).symm.trans (headDoom_true i (fate.symm.trans flag))
  rw [d] at fate
  exact (safe (.inl (fate.symm.trans flag))).elim

/-- A marked output inside the last 2Q ages came from the same marked address.
The only larger age increase is a real backward crossing from zero. -/
theorem actual {x : ℤ} {u v : Time} (read : PhysicalRead j.A x u v)
    (mem : member j.A x v) (flag : (j.data x v).core.val.doomed = true)
    (close : j.s.U-2*j.s.Q < (j.data x v).core.val.age.val) :
    member j.A x u ∧ (j.data x u).core.val.addr = (j.data x v).core.val.addr ∧
      (j.data x u).core.val.doomed = true ∧ ((j.data x v).core.val.age.val ≤ (j.data x u).core.val.age.val+1 ∨
        Fifteen.reverseCut (j.data x u).core.val.age (j.data x v).core.val.age) :=
  step j (i:=j.readControl x u) (z:=j.data x v)
    (j.physical (atTime j.h u) x (j.h x v) read.called) mem flag close

end
end Gacs.Paper.Frontier.Cradle.Glass.Shut

