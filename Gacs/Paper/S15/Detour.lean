module

public import Gacs.Paper.S15.Corridor

/-! L15.5. Place the one horizontal
series between the upper and lower slow
portions, keeping the full list of vertices.
Identify exactly which parts of the island
argument are still needed to apply it. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {a n : ℕ}

def access (x : ℤ) (a n : ℕ) :=
  ∃ b ≥ a, ∃ z y j k ps, stretch A z b ps x n ∧
    Corridor A z y b k j ∧ band A y a b

def skirts (x : ℤ) (a n : ℕ) :=
  ∃ m ≥ a, ∃ b i y z ls hs us,
    stops A a i m ∧ stretch A i m ls y b ∧
    Chain (sideways A) (tick y b) hs (tick z b) ∧ hs.length ≤ delta ∧
    stretch A z b us x n

/-- From the horizontal escape described
on pp.148–149 one gets the stated trace or
a pair of actual consecutive parent changes
at the reached site. The latter alternative
is never dropped as a timing shortcut. -/
theorem detour (g : Grid A) (v : cleanStep A) (r : LocalWrites A)
    (e : access A x a n) :
    skirts A x a n ∨
    ∃ b ≥ a, ∃ z y j k ps, stretch A z b ps x n ∧
      Corridor A z y b k j ∧ band A y a b ∧ twice A y a b := by
  obtain ⟨b,t,z,y,j,k,ps,f,o,w⟩ := e
  have d : liveAt A y b := by
    have q := o.chain.1 0 (by omega)
    simpa only [sites,ray,Nat.cast_zero,zero_mul,add_zero,face,atCell,tick,liveAt] using q
  rcases skirt_two A g v r t w d with ⟨m,l,i,ls,c,u,_⟩|h
  · obtain ⟨hs,p,q,_⟩ := walk A g o
    exact Or.inl ⟨m,l,b,i,y,z,ls,hs,ps,u,c,p,q.le.trans o.count,f⟩
  exact Or.inr ⟨b,t,z,y,j,k,ps,f,o,w,h⟩

/-- Every row step is a slow step of the
p.150 reading, and all such links including
the parent case are path links. -/
theorem row_link {p q : Event} (e : rowStep A p q) : link150 A p q := by
  rcases e.1 with (v|f)|g
  · exact Or.inl (Or.inl v.1)
  · exact Or.inl (Or.inr (Or.inr f))
  exact Or.inr g

/-- The assembled trace is an actual path
to the original starting point. Both vertical
and parental portions are slow, and every
extra link belongs to one consecutive series
of at most Δ approved horizontal links. -/
theorem assembled (h : skirts A x a n) :
    ∃ m ≥ a, ∃ b i y z ls hs us, stops A a i m ∧
      Chain (link150 A) (tick i m) (ls++hs++us) (tick x n) ∧
      Chain (slowStep A) (tick i m) ls (tick y b) ∧
      Chain (sideways A) (tick y b) hs (tick z b) ∧
      Chain (slowStep A) (tick z b) us (tick x n) ∧
      hs.length ≤ delta ∧ (ls++hs++us).length + m = n + hs.length := by
  obtain ⟨m,d,b,i,y,z,ls,hs,us,k,l,h',w,r⟩ := h
  have c := weaken l.1 (fun _ _ e => row_link A e)
  have t := weaken r.1 (fun _ _ e => row_link A e)
  have j : Chain (link150 A) (tick y b) hs (tick z b) :=
    weaken h' (fun _ _ e => Or.inl (Or.inr (Or.inl e.1)))
  refine ⟨m,d,b,i,y,z,ls,hs,us,k,join (join c j) t,weaken l.1 (fun _ _ e => e.1),
    h',weaken r.1 (fun _ _ e => e.1),w,?_⟩
  have p := l.2.1
  have q := r.2.1
  simp only [List.length_append]
  omega

end
end Gacs.Paper.Fifteen
