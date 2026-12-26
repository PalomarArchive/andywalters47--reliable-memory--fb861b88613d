module

public import Gacs.Paper.Frontier.WorkBandExchange

/-! §20.2. Two occupied neighbors exactly one upper pitch away determine the visible inputs at a shared date. The wider observation rules out a concealed marker between them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle

open Loading.Post
variable (j : Stage D δ) (e : j.Task)

theorem beforeNext (time : t ∈ Set.Ico e.u e.v) :
    decoded j.r j.h e.x t = decoded j.r j.h e.x e.u :=
  Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
    e.event.2.2.1 time.1 time.2

theorem observed (wide : Twenty.guarded j.r j.h e.x e.a true)
    (time : t ∈ Set.Ioo e.u e.v) (d : Bool)
    (seen : j.U.L.present (decoded j.r j.h (Loading.Post.body j e.x d) t)) :
    Ten.port j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x d =
      (decoded j.r j.h (Loading.Post.body j e.x d) t,
        decide (j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h (Loading.Post.body j e.x d) t))) := by
  have now := beforeNext j e ⟨time.1.le,time.2⟩
  have pos : 0 < j.s.next.B := (scales_pos j.s.plan.large (j.s.n+1)).1
  have sight : Ten.neighbor j.U.L j.s.next.B (atTime (decoded j.r j.h) t)
      e.x d (Loading.Post.body j e.x d) := by
    have me : j.U.L.present (decoded j.r j.h e.x t) := now.symm ▸ e.event.2.1
    refine ⟨me,seen,?_,?_⟩
    · cases d <;> simp only [Loading.Post.body,Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false,ite_true]
        <;> omega
    intro y between bad
    have active : Ten.active j.s.next.high e.a t := by
      have cap : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
      exact ⟨((Twenty.first j.r j.h e.event).1.trans_lt time.1).trans_le le_self_add,
        (time.2.le.trans cap).trans (add_le_add le_rfl (by gcongr;norm_num))⟩
    apply wide t active
    refine ⟨y,(Ten.in_I (B:=j.s.next.B)).mpr ?_,bad⟩
    simp only [ite_true]
    cases d <;> simp only [Ten.straddles,Loading.Post.body,Ten.shift,Bool.false_eq_true,ite_false,ite_true]
      at between <;> omega
  refine (Ten.port_of_neighbor j.U.L (B:=j.s.next.B) ((Nineteen.regular j.r j.h j.gridline).legal t) sight).trans ?_
  simp [Loading.Post.body,atTime]
  rfl

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
