module

public import Gacs.Paper.Frontier.DuetArcInside

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

theorem backArc : BackGoal := by
  intro g j e wet init s strike
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,ht,_⟩ := strike
  obtain ⟨prior,_⟩ := past e wet init ⟨t,ht⟩
  obtain ⟨y,hit⟩ := ht.2
  change hitAt j.s j.L j.h e.x e.a false y t at hit
  have direct {i : ℕ} (on : i < j.s.Q) {z : ℤ}
      (h : 100*|z-Nineteen.place j.s e.x i| ≤ 9*(j.s.next.B:ℤ)) :
      z ∈ Ten.I j.s.next.B e.x false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) h
  constructor
  · obtain ⟨i,on,safe⟩ := farEnd j.s e.x y
    refine ⟨i,on,?_⟩
    intro z near w date time bad
    have damage : hitAt j.s j.L j.h e.x e.a false z w :=
      ⟨direct on near,arcInside e le_self_add le_rfl date time,bad⟩
    refine safe z near (Twenty.grouped (s:=j.s) j.r j.h e.openAt hit damage ?_).1
    have l := Ten.in_I.mp hit.1
    have r := Ten.in_I.mp damage.1
    simp only [Bool.false_eq_true,ite_false] at l r
    rw [abs_lt]
    omega
  intro v stop reach i on z near w date time bad
  have d := arcInside e reach (le_self_add.trans stop) date time
  exact prior w (date.trans stop) ⟨z,direct on near,d,bad⟩

#print axioms backArc
#print axioms launched

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

