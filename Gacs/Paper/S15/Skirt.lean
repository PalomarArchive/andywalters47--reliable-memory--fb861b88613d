module

public import Gacs.Paper.S15.Transfer

/-! L15.5 part 2 under the p.150 germ
reading. Construct the trace in the actual
I₁ clearance. If it cannot be so obtained,
locate two actual successive parental moves
and the complete intervening vertical trace. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {a n : ℕ}

def runsBack (x : ℤ) (a n : ℕ) :=
  ∃ m ≥ a, ∃ y ps, stretch A y m ps x n ∧ stops A a y m ∧
    ((y = x ∧ Chain (vertical A) (tick y m) ps (tick x n)) ∨
      ∃ t hs qs, pillar A y m t hs ∧ transfer A y t x ∧ pillar A x (t+1) n qs ∧
        ps = hs ++ tick x (t+1) :: qs)

def twice (x : ℤ) (a n : ℕ) :=
  ∃ b t y z hs qs, a ≤ b ∧ b < t ∧ t < n ∧
    transfer A z b y ∧ pillar A y (b+1) t hs ∧
    transfer A y t x ∧ pillar A x (t+1) n qs

/-- In the proposed skirting band the
actual local tests deliver a slow trace with
at most one parental link, or a specific
two-link genealogy. The latter alternative
does not merely posit a short donor timer. -/
theorem skirt_two (g : Grid A) (v : cleanStep A) (r : LocalWrites A)
    (d : a ≤ n) (h : band A x a n) (l : liveAt A x n) :
    runsBack A x a n ∨ twice A x a n := by
  obtain ⟨i,s,b,q,ps,w⟩ := pillar_in A g d h (by simp : |x-x| ≤ 1) l
  rcases parent_in A g v r s b h (by simp : |x-x| ≤ 1) q w.1.2.2.2.2 with
    e|⟨t,k,y,j,z⟩
  · exact Or.inl ⟨i,s,x,ps,w.1,e,Or.inl ⟨rfl,w.2⟩⟩
  subst i
  have e := z.1.le
  have h' : band A x a t := ⟨h.1,fun i a p => h.2 i a (by omega)⟩
  obtain ⟨m,i,f,o,qs,c⟩ := pillar_in A g k h' e z.2.2.1.2.2.1
  rcases parent_in A g v r i f h' e o c.1.2.2.2.2 with
    p|⟨u,u',y',r',d'⟩
  · have q' := combine A c.1 (combine A (across_one A z) w.1)
    exact Or.inl ⟨m,i,y,_,q',p,Or.inr ⟨t,qs,ps,c,z,w,rfl⟩⟩
  subst m
  exact Or.inr ⟨u,t,y,y',qs,ps,u',f,b,d',c,z,w⟩

def purgeCalls := (delta+1)*(p₀+1)

/-- If the short-time skirting construction
fails, the first birth and the next use as
donor occur strictly less than one (15.2)
interval apart, with actual row positions
and activations. This isolates the precise
remaining exclusion needed on p.149. -/
theorem short_pair (g : Grid A) (v : cleanStep A) (r : LocalWrites A)
    (d : a ≤ n) (budget : n ≤ a+purgeCalls) (h : band A x a n)
    (l : liveAt A x n) (e : ¬runsBack A x a n) :
    ∃ b t y z, a ≤ b ∧ b < t ∧ t < n ∧ t < (b+1)+purgeCalls ∧
      transfer A z b y ∧ transfer A y t x ∧
      ∃ hs, pillar A y (b+1) t hs := by
  obtain ⟨b,t,y,z,q,_,f,j,k,m,p,o,_⟩ := (skirt_two A g v r d h l).resolve_left e
  exact ⟨b,t,y,z,f,j,k,by omega,m,o,q,p⟩

end
end Gacs.Paper.Fifteen
