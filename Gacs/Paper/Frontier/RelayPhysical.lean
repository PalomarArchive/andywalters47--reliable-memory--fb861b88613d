module

public import Gacs.Paper.Frontier.RelayBack

/-! One-step rule on a physical WorkBand passage implies a spatial
vote at the final loaded argument. No assumption of synchronized
loads or a single effective sample date for all pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o : ℤ} {lo hi v t : Time} {pivot i k h x a : ℕ} {r : Fin 3}

variable {wire tag : j.L.S → Bool}
variable (b : Passage j o lo hi pivot r)
    (short : ∀ i < j.s.Q, heightAt j o i lo + 7000 < h)
    (rule : Performs j o lo hi h x a tag wire) (ne : x ≠ a)

def actual : RelayVote.Passage j.s.Q x a Time where
  on := fun i n v => spotted j o lo hi h i n v ∧ n < 347*j.s.Q
  tag := laneAt j o tag
  wire := laneAt j o wire
  previous := by
    intro i n w on whenN k low limit quiet
    obtain ⟨⟨range,nAt⟩,active⟩ := whenN
    have hit : h+k < heightAt j o i w := by omega
    let datum (u : Time) := actBit
      (RelayVote.read x (laneAt j o tag) (laneAt j o wire) i u)
      (laneAt j o wire i u) (RelayVote.gate j.s.Q i k x a)
    obtain ⟨u,t,lu,tw,op,atK,_,eq,_⟩ :=
      back b short on range (h+k) (Nat.le_add_right _ _) hit wire datum (by
        intro p y lx yh real phase upper
        let c := heightAt j o i p - h
        have enough : heightAt j o i p ≤ h+n := by omega
        have live : heightAt j o i p = h+c := by unfold c;omega
        change laneAt j o wire i y = _
        rw [rule on lx yh real c (by omega) live]
        split
        next same =>
          rw [show c = k by omega]
        next later =>
          rw [quiet c (by omega) (by omega)]
          simp [RelayVote.hold,actBit,RelayVote.read,ne.symm,laneAt])
    have visit : u ∈ Set.Icc lo hi := ⟨lu.le,op.before.le.trans (tw.trans range.2)⟩
    refine ⟨u,⟨⟨visit,by omega⟩,by omega⟩,?_,eq⟩
    intro side start inside
    obtain ⟨z,atZ,earlier,later⟩ := neighbors b on u visit k atK side start inside
    exact ⟨z,⟨atZ,by omega⟩,earlier,later⟩

theorem physical : PhysicalGoal := by
  intro D δ j o lo hi pivot h x y r tag wire ne p short rule i on v date step
  let a := actual p short rule ne
  have bound : 8 ≤ j.s.Q := by have := (stages j.s).1; omega
  have time : a.on i (347*j.s.Q-1) v := ⟨⟨date,by omega⟩,by omega⟩
  obtain ⟨l,c,z,hl,hc,hz,eq⟩ := (RelayVote.spread bound a on time (by omega) (by omega)).1
  exact ⟨l,c,z,hl.1,hc.1,hz.1,eq⟩
end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
