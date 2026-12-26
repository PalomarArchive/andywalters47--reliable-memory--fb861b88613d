module

public import Pace22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage Blank
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

namespace Pace
/-- At the real caller, the whole 130 UH case has an actual late strike and a
    common long history even when the last stamp is missing or postdates b. -/
theorem window (e : j.New)
    (noRecent : ¬RecentStrike j e) (noBook : ¬BlankBook j e) (noVac : ¬DryVacant j e)
    (owner : LastOwner (g:=g) j e.x x b e.v) (time : e.v ≤ b+130*cycleCost j) :
    let c := bookStart j e.v
    e.v = c+2*j.s.next.high ∧ c+132*cycleCost j ≤ b ∧
      ∃ X z, Cluster j e.x c e.v X z ∧ Hit j e.x c e.v X z ∧ b < z+2000000*j.s.high := by
  let c := bookStart j e.v
  have recent := book_recent j e.v
  have pos := Damage.positive j.s
  have large := room j
  have fee := reserveCost j
  have price := duration j
  have first : j.s.next.high < e.v := le_add_self.trans_lt e.late
  have floor : c+2000000*j.s.high < b := by
    rcases book_cases j e.v with start|late
    · rw [show c = _ from start]
      rify at pos large fee price time first ⊢
      linarith only [pos,large,fee,price,time,first]
    change e.v = c+2*j.s.next.high at late
    rify at pos large fee price time late ⊢
    linarith only [pos,large,fee,price,time,late]
  have found : ∃ X z, Cluster j e.x c e.v X z ∧ Hit j e.x c e.v X z ∧
      b < z+2000000*j.s.high := by
    by_cases prior : ∃ d, RecentStamp j e.x d e.v
    · obtain ⟨d,prev⟩ := prior
      obtain ⟨u,du,uv,past,last⟩ := j.latest_before prev.stamp prev.strict
      have old : LastStamp j e.x u e.v :=
        ⟨⟨past,uv,prev.recent.trans (add_le_add_left du _)⟩,last⟩
      have near : ∃ X z, Hit j e.x u e.v X z := by
        by_contra missing
        exact noVac ⟨u,old,fun X z hit => missing ⟨X,z,hit⟩⟩
      obtain ⟨X,z,h⟩ := near
      have after : b < z+2000000*j.s.high :=
        lt_of_not_ge fun early => noRecent ⟨u,X,z,x,b,old,Damage.cluster_of old h,owner,early⟩
      have cz : c < z := lt_of_add_lt_add_right (floor.trans after)
      have hit : Hit j e.x c e.v X z :=
        ⟨h.1,cz.trans_le le_self_add,h.2.2⟩
      exact ⟨X,z,Blank.cluster_of (e:=e) recent hit,hit,after⟩
    obtain ⟨X,z,cluster⟩ := book_cluster e
    have after : b < z+2000000*j.s.high :=
      lt_of_not_ge fun early => noBook ⟨prior,x,b,X,z,owner,cluster,.inl early⟩
    refine ⟨X,z,cluster,?_,after⟩
    rcases cluster.anchor with eq|hit
    · rw [eq] at after; exact (floor.not_ge after.le).elim
    exact hit
  obtain ⟨X,z,cluster,hit,after⟩ := found
  rcases book_cases j e.v with start|late
  · exact (startup_clear (e:=e) recent start hit).elim
  refine ⟨late,?_,X,z,cluster,hit,after⟩
  rify at late price time ⊢;linarith only [late,price,time,NNReal.coe_nonneg (cycleCost j)]

end Pace
end
end Gacs.Paper.Frontier.Cradle.Glass
