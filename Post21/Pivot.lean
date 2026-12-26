module

public import Post21.Sync

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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

open Ridge Ridge.Barrier Damage
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem latePivot (cluster : Cluster j o c t X z)
    (stop : w ≤ t) (warm : a+j.s.high < w)
    (voted : Cradle.Splice.Voted j o a w dye) :
    MatureLine (g:=g) j o (z+1000*j.s.high) w dye ∨
    ∃ u, z+20*j.s.high ≤ u ∧ u < w ∧
      (∀ i < j.s.Q, posAge j (pitch j o i) u < Rain.base j.s) ∧
      ∀ p ∈ Set.Icc u w, Cradle.Splice.Mark j o p dye (lossJ j.s) := by
  obtain ⟨n,ramp,minimal⟩ := Cradle.Splice.pivot j warm voted
  rcases le_or_gt (n:Time) (z+1000*j.s.high) with first|later
  · exact .inl (fun p date => ramp.2 p ⟨first.trans date.1,date.2⟩)
  right
  have unit := oneHigh j
  have pos := Impact.positive j
  cases n with
  | zero => simp at later
  | succ k =>
    let r := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : r = v+1 := by simp [r,v]
    have earlier : v < r := by rw [tk];simp
    change z+1000*j.s.high < r at later
    obtain ⟨b,pay⟩ := exists_add_of_le (show 400*j.s.high ≤ r by
      rify at later pos ⊢;linarith only [later,pos,NNReal.coe_nonneg z])
    have after : z+20*j.s.high ≤ b := by
      rify at pay later pos ⊢;linarith only [pay,later,pos]
    have near : b+267*j.s.high < v := by
      rify at tk pay unit ⊢;linarith only [tk,pay,unit]
    have window : r ≤ b + reachSpan j.s := by
      rw [pay,add_comm]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (shortSpan j))
    have survey := postBank cluster (b:=r) (ramp.1.trans stop) after window
    have below : ¬Cradle.Splice.Mark j o v dye (12000*j.s.Q) := stepBack ramp minimal
    have last := ramp.2 r ⟨le_rfl,ramp.1⟩
    have fee : 12000*j.s.Q ≤ lossJ j.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,after.trans (le_self_add.trans near.le),earlier.trans_le ramp.1,?_,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro m edge
      have retreat := backMark survey last near earlier.le
      obtain ⟨old,addr,col⟩ := retreat.1 m edge
      have spread := retreat.2 i site m edge
      refine ⟨⟨old.live,old.former,?_⟩,addr,col⟩
      change j.s.U-1 ≤ posAge j (pitch j o m) v + 12000*j.s.Q
      unfold Rain.base at late
      omega
    intro p range
    rcases le_total p r with early|late
    · exact (backMark survey last (near.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 p ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩


theorem lateSheet (cluster : Cluster j o c t X z)
    (stop : w ≤ t) (start : z+1000*j.s.high ≤ w)
    (line : MatureLine (g:=g) j o (z+1000*j.s.high) w dye) :
    ∀ p ∈ Set.Icc (z+288*j.s.high) w, Cradle.Splice.Mark j o p dye (lossJ j.s) := by
  intro p date
  rcases le_total p (z+1000*j.s.high) with prev|late
  · have pos := Impact.positive j
    have paid := postBank cluster (start.trans stop) (a:=z+20*j.s.high) le_rfl
      (le_trans (add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
        (add_le_add_right (shortSpan j) _))
    have warm : z+20*j.s.high+267*j.s.high < z+288*j.s.high := by
      rify at pos ⊢;linarith only [pos]
    exact (backMark paid (line _ ⟨le_rfl,start⟩) (warm.trans_le date.1) prev).1
  intro i site
  obtain ⟨m,addr,col⟩ := line _ ⟨late,date.2⟩ i site
  have fee : 12000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
