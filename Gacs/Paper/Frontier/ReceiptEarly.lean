module

public import Gacs.Paper.S17.ClockRead
public import Gacs.Paper.S14.Recent

/-! §18.1. For one member column, a read in the first sixteenth of a dwell forces every stamp held two lower dwells to be sampled before extinction. At the physical level the grid supplies these reads without any phase hypothesis. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Fourteen Fifteen Seventeen
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a b w u t v : Time}

/-- Strengthening only at actual successive changes within the occupied interval. -/
def Quick (A : Scene s S D) (x : ℤ) (a b : Time) :=
  ∀ ⦃w t⦄, a ≤ w → t ≤ b → switch A.h x w → Seven.nextSwitch A.h x w t →
    ∃ u, w < u ∧ u ≤ w+A.M.P.lower/16 ∧ Gap15.producedAt A x u t

theorem bottom (r : MemberRun A x a b) (d : discrete A.h) (p : A.M.P.upper = 1) :
    Quick A x a b := by
  intro w t low high initial final
  have active := r.run.occupied _ low (final.1.le.trans high)
  have g := r.tests t ⟨low.trans final.1.le,high⟩
  obtain ⟨v,wv,wait,_,_,call⟩ := observation r.ground.tests r.ground.regular.right
    r.ground.regular.finite initial final active g
  have finish : t ≤ w+1 := p ▸
    Fourteen.upper r.ground.tests final active (arm_self _ g) r.ground.regular.right
  have q := A.M.P.pos
  have vt : v < t := (lt_add_of_pos_right _ (by positivity : 0 < A.M.P.lower/4)).trans_le wait
  let u := min v (w+A.M.P.lower/16)
  have start : w < u := lt_min wv (lt_add_of_pos_right _ (by positivity))
  have equality : atTime A.h u = atTime A.h v := by
    obtain ⟨n,eq⟩ := switches_integer d initial
    have l : (n:Time) ≤ u := eq ▸ start.le
    have h : v < (n:Time)+1 := by rw [←eq];exact vt.trans_le finish
    have row (y : Time) (e : u ≤ y) (z : y ≤ v) : ⌊y⌋₊ = n :=
      le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr
        (by rw [Nat.cast_succ];exact z.trans_lt h))) ((Nat.le_floor_iff zero_le).mpr (l.trans e))
    funext k
    exact (d k u).trans ((congrArg (fun i : ℕ => A.h k i)
      ((row _ le_rfl (min_le_left _ _)).trans (row _ (min_le_left _ _) le_rfl).symm)).trans (d k v).symm)
  refine ⟨u,start,min_le_right _ _,?_⟩
  unfold Gap15.producedAt
  rw [equality]
  exact call

theorem call (r : MemberRun A x a b) (early : Quick A x a b)
    (low : a ≤ w) (high : t ≤ b) (initial : switch A.h x w) (final : Seven.nextSwitch A.h x w t) :
    ∃ u, w < u ∧ u ≤ w+A.M.P.lower/16 ∧ PhysicalRead A x u t := by
  obtain ⟨v,left,right,action⟩ := early low high initial final
  have l := r.separated_calls low final.1 high initial final.2.1
  have pos := A.M.P.pos
  have vt : v < t :=
    right.trans_lt ((add_lt_add_right (div_lt_self pos (by norm_num : (1:Time) < 16)) w).trans_le l)
  have h := Fourteen.upper r.ground.tests final (r.run.occupied _ low (final.1.le.trans high))
    (arm_self _ (r.tests t ⟨low.trans final.1.le,high⟩)) r.ground.regular.right
  refine ⟨v,left,right,vt,h.trans_lt (add_lt_add_left left _),action,?_,?_⟩
  · exact fun y a₀ b₀ => (throughout r.ground.regular.right final (left.le.trans a₀) b₀).trans
      (throughout r.ground.regular.right final left.le vt).symm
  exact fun y d q c => q.not_ge (final.2.2 y (left.trans d) c)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

