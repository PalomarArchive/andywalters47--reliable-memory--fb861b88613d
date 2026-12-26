module

public import Gacs.Paper.Frontier.ShelterSelect

/-! §19.11. An observation of all three banks in the final idle
interval is taken on the same core as the selected launches. At this
date every member has finished the last pass and none has committed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}


theorem snap : SnapGoal := by
  intro g j e s
  let q := (completed e).window
  let z := s.above
  have size := s.above.core.size
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  let last := untilEnd j.s 2
  obtain ⟨low,mid,high⟩ := priced j.s 2 room size
  change start j.s 2 + 7000 < last + 2*j.s.Q at mid
  change last + 2*j.s.Q + 100*j.s.Q ≤ j.s.growing at high
  have free : ∃ w, ∃ m, Gate q s.pivot s.summit m w ∧
      last + 20*j.s.Q ≤ m ∧ m ≤ last + 60*j.s.Q ∧ ¬risk q w w := by
    obtain ⟨x,p⟩ := z.pass (n:=last + 20*j.s.Q) room (by omega) (by omega)
    obtain ⟨y,f⟩ := z.pass (n:=last + 60*j.s.Q) room (by omega) (by omega)
    by_cases danger : risk q x x
    · refine ⟨y,_,f,by omega,le_rfl,?_⟩
      obtain ⟨u,hu,m,n⟩ := danger
      rintro ⟨v,hv,k,l⟩
      exact far (a:=x) (d:=y) (u:=u) (v:=v) z p f (by omega)
        ⟨m,n⟩ ⟨k,l⟩ (Twenty.brief j.r j.h q.guarded hu hv)
    exact ⟨x,_,p,le_rfl,by omega,danger⟩
  obtain ⟨w,m,land,lo,hi,dry⟩ := free
  have hit := land.hi.le.trans z.date.2
  have full : members j.r j.h q.y w := by
    by_contra wrong
    obtain ⟨u,h,l,r⟩ := (z.measured w ⟨land.lo.le,land.hi.le⟩).2.2 wrong
    exact dry ⟨u,h.2,l,r⟩
  have prior := (s.process 2).exit.ordered land (by unfold stop; unfold last at lo; omega)
  refine ⟨w,⟨land.lo.le,hit⟩,full,dry,prior,?_⟩
  intro k on
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have l : heightAt j q.y s.pivot w ≤ heightAt j q.y k w + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) full.2.1 on s.pivot pos (by omega) (by omega)
  have h : heightAt j q.y k w ≤ heightAt j q.y s.pivot w + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) full.2.1 pos k on (by omega) (by omega)
  rw [land.age] at l h
  change last < heightAt j q.y k w ∧ heightAt j q.y k w ≤ last + 61*j.s.Q
  omega

#print axioms snap

end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
