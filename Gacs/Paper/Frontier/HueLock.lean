module

public import Gacs.Paper.Frontier.HueLoss

/-! §§14.6, 21.12. A mark lasts. As long as a cell is a germ or a retired germ, and no germ of its own color shows on the marked side,
every read of the cell finds the mark. So such a cell is not lost to a germ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- A state whose stored marks are read: a germ, or a retired germ. -/
def Trusts {s : Level} (d : Control.D s) : Prop := d.kind = .germ ∨ d.kind = .latent ∧ d.death.dying = true

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- The trust lasts over a call unless the cell leaves or becomes an arm or a member. -/
theorem trusts_call (step : Follows i d) (old : Trusts i.center.2) (on : d.kind ≠ .vac) (soft : ¬Kind.solid d.kind) : Trusts d := by
  by_cases lat : d.kind = .latent
  swap
  · left
    by_contra no
    exact soft ⟨⟨on,lat⟩,no⟩
  right
  refine ⟨lat,?_⟩
  rw [step.kind] at lat
  have same : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := step.on on
    unfold put; split <;> rfl
  rw [same]
  rcases old with germ|⟨sleep,flag⟩
  · exact retired_flag germ lat
  have wake := change_latent _ step.clean sleep
  generalize change i = e at wake lat
  cases wake with
  | start => exact Kind.noConfusion lat
  | hold => exact flag
  | gone => exact Kind.noConfusion lat
  | member => exact Kind.noConfusion lat
  | expand j k x _ _ a _ c => exact (c.1.2 lat).elim

/-- One call of a trusted cell with a mark writes the mark. -/
theorem mark_call (step : Follows i d) (old : Trusts i.center.2) (on : d.kind ≠ .vac) (soft : ¬Kind.solid d.kind) {j : Bool}
    (mark : hueMark i j) : Trusts d ∧ hueHeld d j := by
  have now := trusts_call step old on soft
  have there : i.center.2.kind ≠ .vac := by rcases old with h|⟨h,_⟩ <;> rw [h] <;> decide
  exact ⟨now,(held_marks i d (Control.marks_write step there (now.imp_right And.left)) j).mpr mark⟩

/-- A stored mark is a mark of the read, unless a germ of the own color shows there. -/
theorem mark_read (old : Trusts i.center.2) {j : Bool} (held : hueHeld i.center.2 j)
    (side : (i.side j).2.kind = .germ → ¬alike i j) : hueMark i j := by
  by_cases g : (i.side j).2.kind = .germ
  · exact .inl ⟨g,side g⟩
  exact .inr ⟨g,old,held⟩

end call

/-- A mark stored at a is stored at every later date, while the cell stands, is never an arm or a member, and no read shows a germ of
its own color on the marked side. -/
theorem mark_run (r : Stage p δ) {x : ℤ} {j : Bool} {a v : Time} (av : a ≤ v)
    (guard : ∀ q ≤ v, Fourteen.guard r.M r.h x q true)
    (old : Trusts (r.data x a)) (held : hueHeld (r.data x a) j)
    (on : ∀ q, a ≤ q → q ≤ v → r.present x q) (soft : ∀ q, a ≤ q → q ≤ v → ¬Kind.solid (r.data x q).kind)
    (side : ∀ q ≤ v, a < q+r.M.P.upper → (switch r.h x a → a < q) → r.present x q → ((r.inputAt x q).side j).2.kind = .germ → ¬alike (r.inputAt x q) j) :
    Trusts (r.data x v) ∧ hueHeld (r.data x v) j := by
  obtain ⟨_,_,k,_⟩ := Stage.pay_calls (fun _ (y : Control.D r.s) => Trusts y ∧ hueHeld y j) av (fun q _ h => guard q h) ⟨old,held⟩
    (fun _ y h => by rcases h.1 with h|⟨h,_⟩ <;> rw [h] <;> decide) (by
      intro b ab bv _ u ub age new step _ _ now
      have here : r.present x u := (p.present _ _).mpr (by
        change (r.data x u).kind ≠ .vac
        rcases now.1 with h|⟨h,_⟩ <;> rw [h] <;> decide)
      exact mark_call step now.1 ((p.present _ _).mp (on b ab.le bv)) (soft b ab.le bv)
        (mark_read now.1 now.2 (side u (ub.le.trans bv) (ab.trans age) new here)))
  exact k

#print axioms mark_run
end
end Gacs.Paper.Frontier.Cradle.Splice
