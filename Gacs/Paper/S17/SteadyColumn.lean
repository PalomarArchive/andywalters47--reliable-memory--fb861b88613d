module

public import Gacs.Paper.S17.OldColumn

/-! G → 16.3. Recover uninterrupted lower occupancy and the actual residue using the measured predecessor switches. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

namespace Column
variable (c : Column A x a b)

/-- Every switch in this interval ends live. It need not
leave the kind unchanged. -/
def unbroken (A : Scene s S D) (x : ℤ) (a b : Time) :=
  ∀ z ∈ Set.Ioc a b, switch A.h x z → (atCell A ⟨x,z⟩).kind.live

include c in
/-- Through a live suffix every earlier observation in the suffix
has exactly the final address residue. The warmup before u
can contain arbitrary deaths. -/
theorem preservedFrom (f : Table A) {t : Time}
    (alive : unbroken A x a b ∨ ∀ v ∈ Set.Icc u t, (atCell A ⟨x,v⟩).kind.live)
    (late : a+A.M.P.upper < u) (order : u ≤ t) (done : t ≤ b)
    (last : presentResidue A x t o) : presentResidue A x u o := by
  have r := c.ground.regular.right
  have finite := c.ground.regular.finite
  obtain ⟨z,zt,sw,eq,maximal⟩ := Thirteen.latest r finite x t
  have out : presentResidue A x z o := by
    unfold presentResidue at last
    simp only [atCell,eq] at last
    exact last
  rcases le_or_gt z u with zu|uz
  · have same : A.h x u = A.h x t := by
      by_contra different
      obtain ⟨j,l,m,k⟩ := change_between r order (Ne.symm different)
      exact l.not_ge ((maximal j m k).trans zu)
    unfold presentResidue
    simp only [atCell,same]
    exact last
  obtain ⟨v,av,q,step,w,_,e,d⟩ := c.previous (late.trans uz) (zt.trans done) sw out.1
  have v₀ : (atCell A ⟨x,v⟩).kind.live := by
    rcases alive with h|alive
    · exact h v ⟨av,step.1.le.trans (zt.trans done)⟩ q
    rcases le_total u v with l|l
    · exact alive v ⟨l,step.1.le.trans zt⟩
    have k := alive u ⟨le_rfl,order⟩
    simp only [atCell,throughout r step l uz] at k
    exact k
  have prev : presentResidue A x v o := by
    refine ⟨v₀,?_⟩
    have l : (atCell A ⟨x,w⟩).kind.live := by simp only [atCell,e]; exact v₀
    have agreement := live_index (f.switch _ _ (Table.vertical d l out.1)) out.1
    have z₀ : index (atCell A ⟨x,w⟩).toHead = o := agreement.trans out.2
    simp only [atCell,e] at z₀
    exact z₀
  rcases le_total v u with l|l
  · unfold presentResidue
    simp only [atCell,throughout r step l uz]
    exact prev
  exact preservedFrom f (alive.imp_right fun g b k => g b ⟨k.1,k.2.trans (step.1.le.trans zt)⟩)
    late l (step.1.le.trans (zt.trans done)) prev
termination_by (c.ground.regular.finite x t).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun j y => ?_,?_⟩
  · rw [Set.Finite.mem_toFinset] at y ⊢
    exact ⟨y.1.trans (step.1.le.trans zt),y.2⟩
  intro h
  have r₀ := h ((finite x t).mem_toFinset.mpr
    (show z ≤ t ∧ switch A.h x z from ⟨zt,sw⟩))
  exact step.1.not_ge (((finite x v).mem_toFinset.mp r₀).1)

include c in
/-- On a column with no dead switch, every late-enough prior
observation is occupied at exactly the final address residue. -/
theorem preserved (f : Table A) (alive : unbroken A x a b)
    (late : a+A.M.P.upper < u) {t : Time} (order : u ≤ t) (done : t ≤ b)
    (last : presentResidue A x t o) : presentResidue A x u o := by
  exact c.preservedFrom f (Or.inl alive) late order done last

end Column

end
end Gacs.Paper.Seventeen.Locus
