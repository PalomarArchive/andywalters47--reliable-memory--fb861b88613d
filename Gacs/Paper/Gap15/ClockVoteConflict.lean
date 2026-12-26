module

public import Gacs.Paper.Gap15.ClockVoteMajority
public import Gacs.Paper.Gap15.ClockVoteUpstream

/-! G · §§13.2, 20.4 → §20.2. The final split is adjacent. Its two contrary Process writes need not be. The first appearance of each value comes from a physical election, even after arbitrarily many maintenance transfers. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}


variable {panel : Panel j}

def observed (j : Stage p e) (panel : Panel j) (o : ℤ) (k : ℕ) (a b l : Time) (d : Bool) :=
  ∃ m u v, a < l ∧ v ≤ b ∧ Source j panel (Nineteen.place j.s o k) l m u v d

def conflict (j : Stage p e) (panel : Panel j) (o : ℤ) (a b : Time) :=
  ∃ i < j.s.Q, ∃ k < j.s.Q, ∃ l r left right,
    observed j panel o i a b l left ∧ observed j panel o k a b r right ∧
    left ≠ right ∧ disagree (panel (j.h (Nineteen.place j.s o i) l))
      (panel (j.h (Nineteen.place j.s o k) r))

theorem contrary (il : i < j.s.Q) (kr : k < j.s.Q) {left right : Bool}
    (p : decided j panel (Nineteen.place j.s o i) a b left)
    (q : decided j panel (Nineteen.place j.s o k) a b right)
    (bad : left ≠ right) : conflict j panel o a b := by
  obtain ⟨l,m,u,v,lo,stop,f⟩ := p
  obtain ⟨r,n,s,t,hi,fin,g⟩ := q
  refine ⟨i,il,k,kr,l,r,left,right,⟨m,u,v,lo,stop,f⟩,⟨n,s,t,hi,fin,g⟩,bad,minority ?_⟩
  exact fun same => bad (f.first.input.symm.trans (same.trans g.first.input))

theorem crossing (law : readsFrom j panel) (strip : j.BodyStrip o a b m)
    (room : 400000000 ≤ j.s.plan.R)
    (start : ∀ k < j.s.Q, ageAt j (Nineteen.place j.s o k) a + 1 < j.s.process)
    (time : a+j.s.high ≤ b) (late : ¬j.belowAt o m b)
    (split : Doom.dissent j o b) : conflict j panel o a b := by
  have backed (i : ℕ) (on : i < j.s.Q) :
      ∃ k < j.s.Q, decided j panel (Nineteen.place j.s o k) a b
        (stateRow j.r j.h o b i).doomed := by
    obtain ⟨n,nq,h⟩ := first_source (d:=(stateRow j.r j.h o b i).doomed)
      strip.localize start time on ⟨above strip.localize on room late time,rfl⟩
    exact ⟨n,nq,votes law (column strip.localize nq time) (notCut strip.localize nq time) (start _ nq) h⟩
  obtain ⟨k,on,bad⟩ := split
  obtain ⟨i,il,left⟩ := backed k (Nat.lt_of_succ_lt on)
  obtain ⟨n,nr,right⟩ := backed _ on
  exact contrary il nr left right bad

theorem direct (law : readsFrom j panel) (strip : j.BodyStrip o a b m)
    (room : 400000000 ≤ j.s.plan.R) (start : lowRow j.r j.h o a)
    (time : a+j.s.high ≤ b) (late : ¬j.belowAt o m b)
    (split : Doom.dissent j o b) : conflict j panel o a b :=
  crossing law strip room (fun _ k => below strip.localize k room start time) time late split

end Ballot
end Stage

end
end Gacs.Paper.Frontier
