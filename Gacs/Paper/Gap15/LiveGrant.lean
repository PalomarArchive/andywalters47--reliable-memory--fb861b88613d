module

public import Gacs.Paper.Gap15.Entry

/-! G, §15.16. Trace uninterrupted membership to an actual lateral animation after the last sweep. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x o : ℤ} {a t T : Time} {G : OpenGap} {m : ℕ}

namespace Sweep
variable (w : Sweep A G a T)

/-- On the swept mesh a member of this origin is born by
a neighboring 14.20 call. Neither a cut in some other kind nor
an address change can fake the start of a new member life.
We keep the complete uninterrupted interval after activation. -/
theorem grant (f : Table A) (l : mesh s G x) (h : w.date x ≤ t) (end' : t ≤ T)
    (k : belonging A o x t) (orders : germOrders A) (ready : A.M.P.upper ≤ a)
    (see : halo A G a T) (dur : byTime s a t m) (less : stopAt s+m < s.U-1) :
    ∃ i v j, w.date x < i ∧ i+s.low/4 ≤ v ∧ v ≤ t ∧ v < i+A.M.P.upper ∧
      switch A.h x v ∧ Ingress A x i v j ∧ ∀ u ∈ Set.Icc v t, belonging A o x u := by
  obtain ⟨u,v,lo,sw,p₀,hi,prev,live⟩ := w.incoming l h k
  have lt := lo.trans_lt p₀.1
  have pos := zero_le.trans_lt lt
  have test := w.clean _ l v ⟨lt,hi.trans end'⟩ p₀.2.1
  have mem := live _ ⟨le_rfl,hi⟩
  have l₀ : (atCell A ⟨x,v⟩).kind.live := by rw [mem.2]; trivial
  have r := w.ground.regular.right
  have old : A.M.L.present (A.h x u) := by
    rcases prior_live A w.ground test.1 l₀ with ⟨z,_⟩|⟨_,d,e⟩
    · exact False.elim (pos.ne' z)
    have b₀ : leftValue A.h x v (A.h x u) :=
      ⟨u,p₀.1,fun _ a₁ b₁ => throughout r p₀ a₁.le b₁⟩
    rwa [left_unique b₀ d]
  obtain ⟨i,y,lag,upper',eq,act⟩ :=
    observation w.ground.tests r w.ground.regular.finite sw p₀ old test.2
  rw [w.low] at lag
  have vi := (lt_add_of_pos_right i (quarter_pos s)).trans_le lag
  have held : holdsUntil A x i v := fun _ l₁ =>
    (throughout r p₀ (y.le.trans l₁.1) l₁.2).trans eq.symm
  have below := lo.trans_lt y
  have d : byTime s a i m := (vi.le.trans hi).trans dur
  have inert : ¬(atCell A ⟨x,i⟩).kind.live := by
    intro live'
    have fit := w.stable_base f l below.le (vi.le.trans (hi.trans end')) d less act live' l₀
    have y' : (atCell A ⟨x,i⟩).kind = .member := by
      rcases f.switch _ _ (Table.vertical act live' l₀) with z|z
      · exact z.1.trans mem.2
      exact w.cutMember f orders ready see l below.le (vi.le.trans (hi.trans end'))
        d less live' z.1
    have past : memberLetter A o x (A.h x i) := ⟨fit.trans mem.1,y'⟩
    rw [eq] at past
    exact prev past
  rcases f.inward act held inert l₀ (Or.inr mem.2) with z|⟨j,e⟩
  · have c := z.1
    rw [mem.2] at c; contradiction
  exact ⟨i,v,j,below,lag,hi,upper',p₀.2.1,e,live⟩

end Sweep

end
end Gacs.Paper.Gap15
