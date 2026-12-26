module

public import Gacs.Paper.Frontier.DuetPaidArcGoal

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

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

theorem recentPass (e : j.Task) {radius : Time} (init : j.startBirth) (arc : PaidArc e radius)
    (warm : a+j.s.high < u) (finish : u+3*j.s.high ≤ e.u)
    (full : Cradle.Splice.Voted j e.x a u dye)
    (fresh : ∀ n, Ramp j e.x u dye n → (∀ l < n, ¬Ramp j e.x u dye l) → e.u ≤ (n:Time)+radius) :
    ∃ v, v+1 ≤ u ∧ e.u ≤ v+1+radius ∧ Cradle.Splice.Passage j e.x v u dye := by
  let r := j
  let o := e.x
  let d := dye
  have funds := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  obtain ⟨n,ramp,minimal⟩ := Cradle.Splice.pivot r warm full
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have charge := fresh n ramp minimal
  have units : (1:Time) ≤ r.s.Q := by
    exact_mod_cast (show 1 ≤ r.s.Q by have := (stages r.s).1;omega)
  have floorTime : (n:Time)+3*r.s.high ≤ e.u := (add_le_add_left ramp.1 _).trans finish
  have reached := arc n floorTime charge
  have sight : deepPast j.s j.L j.h e.x n := by
    simpa [Nineteen.place] using reached 0 (by have := (stages j.s).1;omega)
  have gap := passFloor init sight last
  have pos : 1 ≤ r.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper r.s.plan.R r.s.n from
      (scales_pos r.s.plan.large r.s.n).2.2)
  cases n with
  | zero => simp at gap
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change 1200*r.s.high < t at gap
    let a₀ := t-400*r.s.high
    have back : a₀+400*r.s.high = t :=
      tsub_add_cancel_of_le (by (rify at gap pos ⊢;linarith only [gap,pos]))
    have floor : 2*r.s.high ≤ a₀ := by (rify at back gap pos ⊢;linarith only [back,gap,pos])
    have lag' : a₀+267*r.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan r.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    have survey : Cradle.Splice.Survey r o a₀ t :=
      fun i on => ⟨reached i on,floor,window⟩
    have below : ¬Cradle.Splice.Mark r o v d (12000*r.s.Q) := stepBack ramp minimal
    have retreat := rollback r funds survey last
    have fee : 12000*r.s.Q ≤ lossJ r.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,by rw [←tk];exact ramp.1,by rw [←tk];exact charge,⟨earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),
      ?_,fun i site => (full i site).2,?_⟩⟩
    · intro i site
      by_contra! late
      apply below
      intro j edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 j edge
      have spread := (retreat v lag' earlier.le).2 i site j edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change r.s.U-1 ≤ posAge r (pitch r o j) v + 12000*r.s.Q
      unfold Rain.base at late
      dsimp only [r,o] at spread ⊢
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

