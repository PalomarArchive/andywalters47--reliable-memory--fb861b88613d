module

public import Vote.Goal
public import Gacs.Paper.Frontier.ShelterSixSnap

/-! CLAUDE_1, 22 December 2026. The lab's ChargeSnapshot for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Six
theorem reading (s : Plan e) : ∃ t, Reading s t := by
  let q := e
  let z := s.above
  have size := s.above.core.size
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  let last := untilEnd j.s 2
  obtain ⟨low,mid,high⟩ := Six.priced j.s 2 room size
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
      exact Six.far (a:=x) (d:=y) (u:=u) (v:=v) z p f (by omega)
        ⟨m,n⟩ ⟨k,l⟩ (Twenty.brief j.r j.h q.guarded hu hv)
    exact ⟨x,_,p,le_rfl,by omega,danger⟩
  obtain ⟨w,m,land,lo,hi,dry⟩ := free
  have full : members j.r j.h q.y w := by
    by_contra wrong
    obtain ⟨u,h,l,r⟩ := (z.measured w ⟨land.lo.le,land.hi.le⟩).2.2 wrong
    exact dry ⟨u,h.2,l,r⟩
  have prior := (s.process 2).exit.ordered land (by unfold Six.stop; unfold last at lo; omega)
  refine ⟨w,⟨_,land⟩,dry,full,prior,?_⟩
  intro k on
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have l : heightAt j q.y s.pivot w ≤ heightAt j q.y k w + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) full.2.1 on s.pivot pos (by omega) (by omega)
  have h : heightAt j q.y k w ≤ heightAt j q.y s.pivot w + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) full.2.1 pos k on (by omega) (by omega)
  rw [land.age] at l h
  change last < heightAt j q.y k w ∧ heightAt j q.y k w ≤ last + 61*j.s.Q
  omega


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
