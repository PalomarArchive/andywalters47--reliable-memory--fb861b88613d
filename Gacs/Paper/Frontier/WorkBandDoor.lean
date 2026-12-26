module

public import Gacs.Paper.Frontier.RowVote
public import Gacs.Paper.Frontier.RelayDoor
public import Gacs.Paper.Frontier.WorkBandSealed

/-! §19.4 → §20.2. Each of the two adjacency bits can be fixed at the physical crossing into Compute. All three passes see that bit, independent of the relative clock phases. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on
def atDoor (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (side value : Bool) :=
  ∃ t ∈ Set.Icc lo hi, heightAt j o i t = j.s.compute+1 ∧
    ((Caller.bank D.toTower j.n (j.h (point j o i) t)).latch.port side).adj = value

/-- Each source of the spatial vote has its own local observation time. -/
def atDoors (j : Stage D δ) (o : ℤ) (lo hi : Time) (side value : Bool) :=
  Adj.trio j.s.Q (fun i => atDoor j o lo hi i side) value

theorem heldAt {side value : Bool} (door : atDoor j o lo hi i side value) :
    Adj.held j o lo hi side i value := by
  obtain ⟨d,range,arrive,read⟩ := door
  intro u visit late
  have same : (Caller.bank a.frame j.n (atPitch a j o u i)).latch =
      (Caller.bank a.frame j.n (atPitch a j o d i)).latch := by
    rcases le_total d u with h|h
    · exact still a j b on range.1 h visit.2 (by omega)
    exact (still a j b on visit.1 h range.2 late).symm
  exact (congrArg (fun l : Latch => (l.port side).adj) same).trans read

theorem atCopy (r : Fin 3) (side value : Bool) (door : atDoors j o lo hi side value) :
    receivesAt j o lo hi i r side value := by
  intro u t lu endAt act age _
  have up : u ≤ hi := act.before.le.trans endAt
  rw [endEq] at age
  obtain ⟨h₀,h₁,h₂⟩ := Adj.locations (s:=j.s)
  have tags : Adj.trio j.s.Q (Adj.heldLate j o lo hi side) value := by
    obtain ⟨l,c,q,left,mid,right,val⟩ := door
    exact ⟨l,c,q,fun t d h => heldAt a j b h₀ left t d (le_self_add.trans h),
      fun t d h => heldAt a j b h₁ mid t d (le_self_add.trans h),
      fun t d h => heldAt a j b h₂ right t d (le_self_add.trans h),val⟩
  have row := Adj.votedRow a j (b.passage 0) (Adj.earlyStretch b) tags
  apply Adj.doors a j (b.passage r) (Adj.entryMargin b r side) _ i on u ⟨lu.le,up⟩ age
  exact ⟨value,value,value,row _ h₀,row _ h₁,row _ h₂,by cases value <;> rfl⟩

omit on in
theorem actualPorts (z : Ten.Input j.U.S) :
    ∃ adj, ∀ r, ports j o lo hi r { z with adjacent := adj } := by
  have budget := (cost (sized a) j.n z).1
  have bound : (links j).base+3*(links j).word < j.s.Q := budget
  have each (d : Bool) (i : ℕ) (h : i < j.s.Q) : ∃ v, atDoor j o lo hi i d v := by
    have room' : j.s.compute ≤ j.s.process := Nat.le_add_right _ _
    obtain ⟨t,rise⟩ := b.locate h le_rfl room'
    exact ⟨_,t,⟨le_self_add.trans rise.warm.le,rise.ends⟩,rise.post,rfl⟩
  have allDoors (d : Bool) : ∃ v, atDoors j o lo hi d v := by
    obtain ⟨h₀,h₁,h₂⟩ := Adj.locations (s:=j.s)
    obtain ⟨l,v₀⟩ := each d _ h₀
    obtain ⟨c,v₁⟩ := each d _ h₁
    obtain ⟨q,v₂⟩ := each d _ h₂
    exact ⟨_,l,c,q,v₀,v₁,v₂,rfl⟩
  choose adj read using allDoors
  refine ⟨adj,fun r d hit => ?_⟩
  let k := (links j).stem+1+Bool.toNat d
  change k < (links j).word at hit
  exact atCopy a j b (by omega : k < j.s.Q) r d _ (read d)

end Loading

end
end Gacs.Paper.Frontier.WorkBand