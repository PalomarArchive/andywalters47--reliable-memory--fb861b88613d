module

public import Gacs.Paper.S17.EarlierOrigin

/-! G → 16.1. Charge the actual switch history of the displaced live column, including the sampled initial dwell and an incomplete terminal dwell. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {z' : Event}

/-- A finite live history between the sampled value and the
antecedent of the next receipt, or the final observed member. -/
structure Holding (A : Scene s S D) (x : ℤ) (u v : Time) where
  n : ℕ
  letters : ℕ → S
  first : letters 0 = A.h x u
  last : letters n = A.h x v
  charges : n ≤ 15000000*s.Q
  elapsed : u+(n:Time)*s.low ≤ v+s.high
  move : ∀ i < n, liveChange A (letters i) (letters (i+1))

/-- Charge the length using the adjacent lower and upper dwell
ratio. This deliberately does not assume ideal March spacing. -/
theorem dwell_length {n : ℕ} (pay : u+(n:Time)*s.low ≤ v)
    (start : a ≤ u) (cost : v ≤ a+reachSpan s) :
    n ≤ 15000000*s.Q := by
  have x : (n:Time)*s.low ≤ reachSpan s :=
    le_of_add_le_add_left (((add_le_add_left start _).trans pay).trans cost)
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s).2.2.1
  apply le_of_mul_le_mul_left _ (show 0 < (2:Time) by norm_num)
  have ratio := (limits s).2.2.2.2
  push_cast
  calc
    _ ≤ 2*reachSpan s := mul_le_mul_of_nonneg_left x zero_le
    _ = 10000000*(s.Q:Time)*(2*s.high) := by unfold reachSpan; ring
    _ ≤ 10000000*(s.Q:Time)*(3*s.low) := mul_le_mul_of_nonneg_left ratio zero_le
    _ = _ := by ring

/-- Every sampled column has a finite live history. The first
letter can have started earlier than the sampled date, but only
after the opening of the physically inspected strip. -/
theorem Column.lifetime (c : Column A z'.x a b) (after : t ≤ z'.t)
    (activeAfter : ∀ q ∈ Set.Icc t z'.t, (atCell A ⟨z'.x,q⟩).kind.live)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x t) (cost : b ≤ a+reachSpan s) :
    Nonempty (Holding A z'.x t z'.t) := by
  have live := activeAfter t ⟨le_rfl,after⟩
  obtain ⟨w,wt,warm,sw⟩ := recent_live c.ground seen live (le_add_self.trans late.le)
  have r := c.ground.regular.right
  obtain ⟨u,ut,stamp,first,last⟩ := Thirteen.latest r c.ground.regular.finite z'.x t
  have opened : a < u := (lt_of_add_lt_add_right (late.trans warm)).trans_le (last _ wt sw)
  have active (v : Time) (l : v ∈ Set.Icc u z'.t) :
      (atCell A ⟨z'.x,v⟩).kind.live := by
    rcases le_total t v with m|m
    · exact activeAfter v ⟨m,l.2⟩
    have eq : A.h z'.x v = A.h z'.x t := by
      by_contra diff
      obtain ⟨b,h,g,q⟩ := change_between r m (Ne.symm diff)
      exact h.not_ge ((last _ g q).trans l.1)
    simp only [atCell,eq]
    exact live
  have o : Occupation A z'.x u z'.t :=
    ⟨c.ground,stamp,ut.trans after,fun v l => (c.ground.letters _ (active v l)).1,
      fun _ l sw => arm_self _ (c.check _ ⟨opened.trans l.1,l.2.trans done⟩ sw).2⟩
  obtain ⟨v,vt,k,end',paid,list,test⟩ := o.history
  rw [c.low] at paid
  refine ⟨⟨k.n,fun i => A.h z'.x (k.t i),?_,?_,
    dwell_length paid opened.le (vt.trans (done.trans cost)),?_,?_⟩⟩
  · rw [k.first]
    exact first.symm
  · rw [k.last]
    exact end'
  · have lastUse := warm.trans_le (add_le_add_left (last _ wt sw) _)
    rw [c.high] at lastUse
    calc
      _ ≤ u+s.high+(k.n:Time)*s.low := add_le_add_left lastUse.le _
      _ = u+(k.n:Time)*s.low+s.high := by ring
      _ ≤ _ := add_le_add_left (paid.trans vt) _
  intro i low
  exact ⟨test i low,active _ (list i low.le),active _ (list _ low)⟩

/-- Apply the paid history bound to an ancestor of a grant. -/
theorem heldFrom.history (h : heldFrom A o t z') (c : Column A z'.x a b)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x t) (cost : b ≤ a+reachSpan s) :
    Nonempty (Holding A z'.x t z'.t) :=
  Column.lifetime c h.1 h.2.2 late done seen cost

end
end Gacs.Paper.Seventeen.Locus
