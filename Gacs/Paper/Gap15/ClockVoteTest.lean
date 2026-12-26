module

public import Gacs.Paper.Gap15.ClockVoteOrigin

/-! G · §16.4 → §§19–20. A recorded split falsifies a physical two-out-of-three vacancy prediction. A disagreement must meet a failed panel, even if each member reads at its own date. -/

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

theorem agreed {left right : Bool}
    (p : decided j panel x a b left) (q : decided j panel y a b right)
    (l : sound j panel x a b d) (r : sound j panel y a b d) : left = right :=
  (p.agree l).trans (q.agree r).symm

theorem conflict.failure (p : conflict j panel o a b) (d : Bool) :
    ∃ k < j.s.Q, ¬sound j panel (Nineteen.place j.s o k) a b d := by
  by_contra! universal
  obtain ⟨i,il,k,on,l,r,_,_,⟨m,u,v,lo,stop,f⟩,⟨n,s,t,hi,fin,g⟩,bad,_⟩ := p
  exact bad (agreed ⟨l,m,u,v,lo,stop,f⟩ ⟨r,n,s,t,hi,fin,g⟩
    (universal _ il) (universal _ on))

theorem conflict.badPanel (p : conflict j panel o a b) (d : Bool) :
    ∃ k < j.s.Q, ∃ l m, a < l ∧ m ≤ b ∧
      PhysicalRead j.A (Nineteen.place j.s o k) l m ∧
      ageAt j (Nineteen.place j.s o k) l+1 = j.s.process ∧
      ageAt j (Nineteen.place j.s o k) m = j.s.process ∧
      ∀ bad : Fin 3, ∃ i, i ≠ bad ∧ panel (j.h (Nineteen.place j.s o k) l) i ≠ d := by
  obtain ⟨k,on,h⟩ := p.failure d
  unfold sound at h
  push Not at h
  exact ⟨k,on,h⟩

end Ballot
end Stage

end
end Gacs.Paper.Frontier
