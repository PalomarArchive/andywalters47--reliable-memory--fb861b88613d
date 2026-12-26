module

public import Gacs.Paper.Frontier.ShelterMove

/-! Two of three Eval blocks have certified physical service.
Each supplied date is an observed switch. Clipping to the work
period leaves every sampled symbol in the frame unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}

theorem enact {B : Prop} (p : Pass j e.x a b i r B) (start : e.u ≤ a)
    (last : b ≤ e.v) (stop : p.cut = p.stop) : Execution g e r p.boot p.stop := by
  have ready (n : ℕ) (on : n < j.s.Q) : e.u ≤ (p.boot n:Time) :=
    start.trans (le_self_add.trans (p.launch n on).warm.le)
  have halt := p.done.ends.trans last
  refine ⟨fun n on => ⟨ready n on,Nat.cast_le.mpr (p.ordered on),
    (p.launch n on).jump,(p.launch n on).post⟩,halt,?_⟩
  intro notice tag w
  let f := Assembly.receiver.frame g j.n
  have fit : f.space < j.s.Q := f.width
  have same (k : ℕ) (x : ℤ) (c : Uniform.closed f.space x) :
      rows g e w k x = p.rows k x := by
    have on : x.toNat < j.s.Q := by unfold Uniform.closed at c;omega
    have early : e.u ≤ w.clock x k := (ready _ on).trans (Nat.cast_le.mpr
      (le_min (p.ordered on) (le_max_left _ _)))
    have late : w.clock x k ≤ e.v := (Nat.cast_le.mpr (min_le_left _ _)).trans halt
    rw [rows,clip,max_eq_right early,min_eq_right late,Pass.rows,Pass.date,stop,point,
      Nineteen.place,Int.toNat_of_nonneg c.1]
    rfl
  constructor
  · intro k x c
    rcases p.published_at fit k x c with idle|⟨q,h⟩
    · exact .inl (by rw [same _ _ c,same _ _ c,idle])
    exact .inr ⟨_,h.replace same c⟩
  have m := p.marks fit (full_price Assembly.receiver g j.n)
  refine ⟨p.mark,m.1,fun k atK => ⟨(m.2 k atK).1,?_⟩⟩
  intro x inner
  obtain ⟨t,u,s,l,h,on⟩ := (m.2 _ atK).2 x inner
  refine ⟨_,_,s,l,h.replace same (Uniform.inside inner),?_⟩
  rw [same _ _ (Uniform.inside inner)]
  exact on

theorem launched : FlightGoal := by
  intro D δ j q big blocks
  obtain ⟨i,core,skip,all⟩ := blocks
  refine ⟨skip,fun r ne => ?_⟩
  obtain ⟨a,b,start,ab,last,low,high,strip,_,dry⟩ := all r ne
  obtain ⟨passage,endAt⟩ := Interval.launch (o:=q.y) big core low high ab strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=q.y) passage endAt
  exact ⟨⟨i,core,a,b,⟨start,ab,last⟩,low,high,p,cut,dry⟩⟩

theorem twice : TimeGoal := by
  intro g j e blocks
  obtain ⟨i,core,skip,bands⟩ := blocks
  refine ⟨skip,fun r ne => ?_⟩
  obtain ⟨a,b,start,ab,last,low,high,strip,_⟩ := bands r ne
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  obtain ⟨passage,endAt⟩ := Interval.launch (o:=e.x) room core low high ab strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=e.x) passage endAt
  exact ⟨p.boot,p.stop,enact p start last cut⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

