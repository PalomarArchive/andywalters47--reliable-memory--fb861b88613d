module

public import Survey23.OneWing
public import Survey23.OneCore

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Home
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Spine Spine.Passage
variable {T : Time}

/-- Move a terminal sighting into the central two-hundred-pitch radius,
leaving six billion half reads after the requested observation date. -/
theorem to_mid (area : Coverage (g:=g) j o r T) (floor : 4*j.s.high ≤ r)
    (spent : Spent (g:=g) j o r T) (terminal : belonging j.A o x T)
    (long : r+11000000000*halfRead j.s ≤ T) :
    ∃ t y, r+6000000000*halfRead j.s ≤ t ∧ t ≤ T ∧ OneCore.mid (g:=g) j o y ∧
      belonging j.A o y t := by
  let l := r+6000000000*halfRead j.s
  have first : r ≤ l := le_self_add
  have fee : l+(j.s.Q:Time)*(5000000000*j.s.high) ≤ T := by
    apply le_trans _ long
    unfold l halfRead
    exact le_of_eq (by ring)
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot terminal
  by_cases h : |(i:ℤ)-Twelve.center j.s| ≤ 200
  · exact ⟨T,_,le_self_add.trans fee,le_rfl,⟨i,rfl,h⟩,terminal⟩
  let D := decide ((i:ℤ) ≤ Twelve.center j.s)
  let k := if D then j.s.Q/2-200 else j.s.Q/2+200
  have width := reach_modulus j.s
  have side : sector j.s o (pitch j o i) D := by
    refine ⟨i,rfl,?_⟩
    rw [abs_le] at h
    simp only [innerAddr,D,decide_eq_true_eq]
    split <;> omega
  have target : sector j.s o (pitch j o k) D := by
    refine ⟨k,rfl,?_⟩
    cases eD : D <;> simp [eD,k,Twelve.center,innerAddr] <;> omega
  have mid : OneCore.mid (g:=g) j o (pitch j o k) := by
    refine ⟨k,rfl,?_⟩
    cases eD : D <;> simp [eD,k,Twelve.center,abs_le];omega
  have bound : k < j.s.Q := by unfold k;split <;> omega
  have work : Spent (g:=g) j o l T := fun t date => spent t ⟨first.trans date.1,date.2⟩
  obtain ⟨t,range,mem⟩ := OneWing.wing (m:=j.s.Q) (area.later first) (floor.trans first) work T
    side target (by omega) (by omega) fee le_rfl terminal
  exact ⟨t,_,range.1,range.2,mid,mem⟩

/-- A pair of earlier sightings at the two sector boundaries suffices
to obtain all required sector observations. -/
theorem spread (area : Coverage (g:=g) j o r T) (floor : 4*j.s.high ≤ r)
    (spent : Spent (g:=g) j o r T)
    (left : r ≤ l) (room : l+5000000000*halfRead j.s ≤ u) (stop : u ≤ T)
    (tips : ∀ D, ∃ k < j.s.Q, sector j.s o (pitch j o k) D ∧ belonging j.A o (pitch j o k) u) :
    Sightings j o l T := by
  intro i on D side
  obtain ⟨k,bound,sector,mem⟩ := tips D
  have work : Spent (g:=g) j o l T := fun t date => spent t ⟨left.trans date.1,date.2⟩
  have fee : l+(j.s.Q:Time)*(5000000000*j.s.high) ≤ u := by
    apply le_trans _ room
    unfold halfRead;exact le_of_eq (by ring)
  exact OneWing.wing (m:=j.s.Q) (area.later left) (floor.trans left) work u
    sector side (by omega) (by omega) fee stop mem
end
end Gacs.Paper.Frontier.Cradle.Glass.Home
