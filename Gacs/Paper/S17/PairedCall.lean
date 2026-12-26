module

public import Gacs.Paper.Frontier.Protected
public import Gacs.Paper.Gap15.ActualGlue

/-! §§16.4–5 → §20.2. Joint reads on the active clock column cannot spend a Die call. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A paired member has no active cause for either half of Die.
The highest strength prevents any extension pressure. -/
theorem no_pressure {i : Ten.Input (Control.S s)} (m : i.center.2.kind = .member)
    (links : ∀ r, Thirteen.paired (Control.cells i) r)
    (peers : ∀ r, (i.side r).2.kind = .member) :
    ¬Control.charged i := by
  rintro (q|⟨r,q⟩|⟨r,q,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|timeout)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · exact q ⟨links r,fun _ => peers r⟩
  · exact q.2.1 (links r)
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  exact (timeout.1.2.1 m).elim

/-- Even a preloaded final timer cannot kill this member.
Its only remaining retirement would require the final age. -/
theorem paired_survives {i : Ten.Input (Control.S s)} {z : Control.D s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member)
    (links : ∀ r, Thirteen.paired (Control.cells i) r)
    (peers : ∀ r, (i.side r).2.kind = .member)
    (early : (Control.cells i).center.age.val < s.U-1) :
    z.kind = .member := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  have no : ¬Control.ending i := fun k => early.ne k.1
  rw [e.kind,Control.change,ite_eq_right l.1,ite_eq_right l.2,
    Control.living,Control.timerOut,ite_eq_right (no_pressure m links peers)]
  dsimp only
  rw [ite_eq_right no]
  exact m

end Stage

end
end Gacs.Paper.Frontier
