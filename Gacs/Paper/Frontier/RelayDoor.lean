module

public import Gacs.Paper.Frontier.RelayDoorGoal

/-! The last read of the physical job depends only on the contact
tags as held after entering Compute. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

theorem slotLate (s : Level) (r : Fin 3) (d : Bool) : s.compute ≤ slotStart s r d :=
  le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

theorem slotAfter (s : Level) (r : Fin 3) (d : Bool) : s.compute + Eval.unit s ≤ slotStart s r d := by
  unfold slotStart Wave.origin
  dsimp only
  omega

theorem doors : DoorGoal := by
  intro g K a δ j o lo hi pivot r d value p early tags i on t date hit
  obtain ⟨l,c,q,left,mid,right,h⟩ := tags
  obtain ⟨u,v,w,hu,hv,hw,out⟩ := physical (rails d) p early (install a j d p) i on t date hit
  have get {x v n z} (ok : rowHeld j o lo hi d x z)
      (seen : spotted j o lo hi (slotStart j.s r d) x n v) (pos : 0 < n) (cap : n ≤ 6*j.s.Q) :
      laneAt j o (tag a j d) x v = z := by
    have := slotAfter j.s r d
    have big := (scheduled (s:=j.s) (r:=r) (d:=d) p.room 0 (k:=7*j.s.Q)
      (by have := (stages j.s).1;omega) rfl).2.1
    have size := (stages j.s).1
    exact ok v seen.1 (by have := seen.2;omega) (by have := seen.2;omega)
  have small := (stages j.s).1
  erw [out,get left hu (by omega) (by unfold RelayVote.left;omega),get mid hv (by omega) (by omega),
    get right hw (by unfold RelayVote.right;omega) (by omega)]
  exact h

theorem entryMargin {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
    {lo hi : Time} {pivot : ℕ} (b : Stretch j o lo hi pivot) (r : Fin 3) (d : Bool) :
    ∀ i < j.s.Q, heightAt j o i lo + 7000 < slotStart j.s r d := by
  intro i on
  have small := (stages j.s).1
  have warm := compute j.s b.room
  have e := b.small on
  exact lt_of_lt_of_le (by omega) (slotLate j.s r d)

theorem locations {s : Level} :
    RelayVote.left s.Q < s.Q ∧ RelayVote.mid s.Q < s.Q ∧ RelayVote.right s.Q < s.Q := by
  have := (stages s).1
  unfold RelayVote.left RelayVote.mid RelayVote.right;omega

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj