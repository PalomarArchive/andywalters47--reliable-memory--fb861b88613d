module

public import Gacs.Paper.Gap15.ClockFieldPort

/-! G · §16.4 → §20.2. A member paired to other members on every interior side cannot be charged, even if a link straddles Finish. Retention of the local field after correction is checked separately. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15
open scoped Control

def cutPorts (i : Ten.Input (Control.S s)) := ∀ side,
    endCell side (Control.cells i).center.toHead ∨
    (Thirteen.paired (Control.cells i) side ∧ (i.side side).2.kind = .member)

theorem cohort_read (on : k < j.s.Q) (row : Nineteen.cohort j.r j.h o t)
    (g : guard j.M j.h (Nineteen.place j.s o k) t true) :
    cutPorts (j.inputAt (Nineteen.place j.s o k) t) := by
  let i := j.inputAt (Nineteen.place j.s o k) t
  intro side
  rcases j.cohort_port on row side with endc|⟨other,sib,_⟩
  · exact .inl endc
  have see : i.adjacent side ∧
      i.side side = j.cell (j.h (near j.A (Nineteen.place j.s o k) side) t) :=
    j.contact_on sib.2.2.2.1 (row.2 k on).2 other g
  refine .inr ⟨⟨see.1,?_⟩,?_⟩
  · change siblings _ ((Control.actor (i.side side)).toCell) side
    rw [see.2]
    exact sib
  change (i.side side).2.kind = _
  rw [see.2]
  exact other

theorem covered_cut {i : Ten.Input (Control.S s)}
    (m : i.center.2.kind = .member) (links : cutPorts i) : ¬Control.charged i := by
  rintro (q|⟨_,q⟩|⟨r,q,d,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨_,q⟩,_⟩|timeout)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · rcases links r with endc|ok
    · exact Control.purge_member _ m d (Or.inl ⟨m,endc⟩)
    exact q ⟨ok.1,fun _ => ok.2⟩
  · rcases links r with endc|ok
    · exact q.2.2 (Or.inl ⟨m,endc⟩)
    exact q.2.1 ok.1
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  exact (timeout.1.2.1 m).elim

theorem survives_cut {i : Ten.Input (Control.S s)} {z : Control.D s}
    (f : Control.Follows i z) (m : i.center.2.kind = .member) (links : cutPorts i)
    (alive : (Control.cells i).center.doomed = false)
    (kept : Control.keepDoom i = false)
    (closed : (Control.cells i).center.age.val ≠ s.process) :
    z.kind = .member ∧ z.core.val.doomed = false := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have last : ¬Control.terminal i := by
    rintro (e|⟨e,_⟩)
    · exact Bool.false_ne_true (alive.symm.trans e)
    exact Kind.noConfusion (m.symm.trans e)
  have k : z.kind = .member := by
    rw [f.kind,Control.change,ite_eq_right live.1,ite_eq_right live.2,Control.living,
      Control.timerOut,ite_eq_right (covered_cut m links)]
    dsimp only
    split
    · rw [Control.finish,ite_eq_right last]; rfl
    exact m
  have g : z.kind.live := by rw [k]; trivial
  refine ⟨k,?_⟩
  have fate := congrArg Head.doomed (f.head g.1)
  rcases (f.survivor live g).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at fate
    change z.core.val.doomed = if Control.decision i then i.center.2.result.doomed
      else Control.headDoom i at fate
    exact fate.trans ((ite_eq_right (fun h => closed h.1)).trans (Control.headDoom_false i kept))
  rw [e] at fate
  exact fate.trans alive

end Stage

end
end Gacs.Paper.Frontier
