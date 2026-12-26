module

public import Gacs.Paper.Gap15.Peel

/-! G → 15.16. Reduce every offending live point to an actual observed boundary call, including through multiple sweeps. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n i k m : ℕ}
    {p : Fields A} {o origin x : ℤ} {t : Time}

/-- Physical predecessor dates cannot decrease in a forward
chain. This also controls which terminal equalities are possible. -/
theorem older_dates {origin : ℤ} {a : Time} {r q : Event}
    (w : Relation.ReflTransGen (older A origin a k) r q) : r.t ≤ q.t := by
  induction w with
  | refl => exact le_rfl
  | tail _ y ih =>
    obtain ⟨_,f,g,_⟩ := y.2.2
    exact ih.trans (le_self_add.trans (f.trans g))

namespace Boundary
variable (b : Boundary p n)

def exception (o origin : ℤ) (k : ℕ) (x : Event) :=
  ∃ j ≤ n, ∃ r q, b.Border o origin k j r q ∧
    Relation.ReflTransGen (older A origin (b.time 0) k) q x

/-- For an anomalous occupant anywhere on a visited strip,
find a particular local incoming call from one of the two physical
endpoints at its actual observation, with a chain to this occupant.
The search ends because each failed attribution shortens the prefix. -/
theorem source (f : Table A) (v : b.surveyed o) (first : k ≤ stopAt s)
    (room : stopAt s+m < s.U-1) (d : byTime s (b.time 0) (b.time (n+1)) m)
    (h : i ≤ n) (early : b.time i ≤ t) (end' : t < b.time (i+1) ∨ (i = n ∧ t ≤ b.time (i+1)))
    (mesh' : mesh s (b.bay o i) x) (kind : tracked (atCell A ⟨x,t⟩).kind)
    (old : anomalous A origin (b.time 0) k ⟨x,t⟩) :
    b.exception o origin k ⟨x,t⟩ := by
  induction i using Nat.strong_induction_on generalizing x t with
  | ind i ih =>
    have last : t ≤ b.time (i+1) := end'.elim (fun l => l.le) And.right
    have dur : byTime s (b.time 0) t m :=
      last.trans ((b.time_mono le_rfl (Nat.succ_le_succ h)).trans d)
    have q := (v i h).sweep.trace f kind first room dur
      (b.behind (v i h) mesh' early) last old
    obtain ⟨j,l,r,y,w,e⟩ := (b.beforeEnd h).peel f (v i h) q
    rcases e with edge|⟨a,g,y₀,y₁,z,c⟩
    · refine ⟨j,l.trans h,r,y,⟨edge.span,edge.side,edge.clear,edge.donor,edge.child,?_,edge.act⟩,w⟩
      intro site₀ z₀
      rcases edge.atEnd site₀ z₀ with ⟨z,r₀⟩|cut
      · have y₀ : y.t ≤ t := older_dates w
        rcases end' with e₀|⟨e₀,_⟩
        · rw [z] at z₀; exact False.elim (e₀.not_ge (z₀.trans y₀))
        exact Or.inl ⟨z.trans e₀,e₀ ▸ (show y.t ≤ b.time (i+1) from r₀)⟩
      exact Or.inr cut
    obtain ⟨j',l',r',y',g',w'⟩ :=
      ih j a (l.trans h) y₀ (Or.inl y₁) g z c.1
    exact ⟨j',l',r',y',g',(w'.tail c).trans w⟩

/-- At a final aligned inner position only an anomalous
boundary animation can prevent the young-germ conclusion.
The endpoint alternatives retain their productive writes. -/
theorem dichotomy (f : Table A) (v : b.surveyed o)
    (g : internal s (b.strip o) origin) (first : k ≤ stopAt s)
    (room : stopAt s+m < s.U-1) (d : byTime s (b.time 0) (b.time (n+1)) m)
    (l : mesh s (b.strip o) x) (a : baseAt A ⟨x,b.time (n+1)⟩ = origin)
    (live : (atCell A ⟨x,b.time (n+1)⟩).kind.live) :
    young A (b.time 0) k x (b.time (n+1)) ∨ b.exception o origin k ⟨x,b.time (n+1)⟩ := by
  by_cases y : young A (b.time 0) k x (b.time (n+1))
  · exact Or.inl y
  refine Or.inr (b.source f v first room d le_rfl (b.ordered n le_rfl) (Or.inr ⟨rfl,le_rfl⟩) l ?_ ⟨live,a,y⟩)
  by_cases g₀ : (atCell A ⟨x,b.time (n+1)⟩).kind = .germ
  · exact Or.inl g₀
  rcases cases_live live g₀ with mem|⟨j,h⟩
  · exact Or.inr mem
  have law := (v n le_rfl).sweep.legal_after f l
    ((v n le_rfl).sweep.stamp x l).2.1 le_rfl live
  exact False.elim ((placed x _ law).2 j h ((inner_iff x _).mpr (g.address l a)))

end Boundary

end
end Gacs.Paper.Gap15
