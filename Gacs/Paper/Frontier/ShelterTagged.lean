module

public import Gacs.Paper.Frontier.ShelterJob

/-! At the end of each spatial vote the actual copy jobs
agree with the three latches at their own reset dates.
This conclusion applies to both surviving passes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

theorem actualTags : TagGoal := by
  intro g j e run init other notice p w i on d u t lu last act before _
  rw [endEq] at before
  have visit : u ∈ Set.Icc p.a p.b := ⟨lu.le,act.before.le.trans last⟩
  have pass := p.run.passage
  obtain ⟨l,m,x,hl,hm,hx,same⟩ := Adj.physical (Adj.rails d) pass (p.margin d)
    (Adj.install (Ribbon.receiver305 g) j d pass) i on u visit before
  obtain ⟨l₀,m₀,x₀⟩ := Adj.locations (s:=j.s)
  have size := (stages j.s).1
  have atDate (z : ℕ) (inside : z < j.s.Q) :
      clip g e (w.tag d z) = (p.run.boot z:Time) := by
    have span := p.run.launch z inside
    have start : e.u ≤ (p.run.boot z:Time) :=
      p.within.1.trans (le_self_add.trans span.warm.le)
    have endAt := span.ends.trans p.within.2.2
    change min e.v (max e.u (p.run.boot z:Time)) = _
    rw [max_eq_right start,min_eq_right endAt]
  have getL := p.same d l₀ (by omega) (by omega) hl
  have getM := p.same d m₀ (by omega) (by omega) hm
  have getR := p.same d x₀ (by omega) (by omega) hx
  unfold Shelter.pin
  dsimp only
  rw [atDate _ l₀,atDate _ m₀,atDate _ x₀]
  unfold Adj.tag at getL getM getR
  rw [getL,getM,getR] at same
  exact same

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
