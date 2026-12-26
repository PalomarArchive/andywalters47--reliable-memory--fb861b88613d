module

public import Gacs.Paper.Frontier.DuetColumn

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

structure Beat (e : j.Task) (s : Six.Schedule (completed e).window)
    (i d : ℕ) (t : Time) : Prop where
  date : t ∈ Set.Ico e.u s.summit
  age : heightAt j e.x i t = d
  rose : ∃ q, e.u < q ∧ PhysicalRead j.A (point j e.x i) q t ∧ heightAt j e.x i q + 1 = d

/-- At one protected pitch every required age has a physical call. -/
theorem Column.crossing (c : Column e s i) (date : v ∈ Set.Ico e.u s.summit)
    (lo : enter j.s ≤ d) (hi : d ≤ heightAt j e.x i v) :
    ∃ t, Beat e s i d t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  have on := c.on
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
  have smallAge : (stateRow j.r j.h e.x e.u s.pivot).age.val + 4223 ≤ j.s.Q := s.above.start
  have low : heightAt j e.x i e.u < d-1 := by
    change (stateRow j.r j.h e.x e.u i).age.val < _
    have ⟨size,_⟩ := stages j.s
    have := compute j.s room
    unfold enter at lo
    omega
  have life := c.run.1.during le_rfl date.1 date.2.le
  obtain ⟨q,x,l,r,call,pre,post,_⟩ := sourceAt life
    (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro a k l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) a life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) low
    (show d-1 < heightAt j e.x i v by omega)
  exact ⟨x,⟨(l.trans call.before).le,r.trans_lt date.2⟩,post.trans (by omega),
    q,l,call,(congrArg Nat.succ pre).trans (by omega)⟩

theorem Beat.before (b : Beat e s i d t) (c : Column e s i)
    (lo : enter j.s ≤ d) (date : v ∈ Set.Ico e.u s.summit)
    (age : d ≤ heightAt j e.x i v) : t ≤ v := by
  by_contra! earlier
  obtain ⟨q,_,rose,old⟩ := b.rose
  by_cases x : v ≤ q
  · have up := c.mono date (lo.trans age) x (rose.before.trans b.date.2).le
    omega
  have same : heightAt j e.x i v = heightAt j e.x i q :=
    congrArg (fun z => (j.A.F z).age.val) (rose.held v (le_of_not_ge x) earlier)
  omega


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

