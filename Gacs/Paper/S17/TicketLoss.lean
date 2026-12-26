module

public import Gacs.Paper.S17.TicketApart
public import Gacs.Paper.Gap15.Backward

/-! §16.4. Any brief meeting broken on a sustained pair costs a real March or Finish write. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15 Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {dir : Bool} {n i : ℕ}

/-- If there is no paid ticket in the last upper dwell, every
age change on a continuously active column used a freeze mark. -/
theorem left_sync (g : PairGrid j.A.h x y a b) (c : MemberRun j.A x a b)
    (h : g.n = n+1) (none : ∀ t, t ≤ b → b < t+j.M.P.upper → ¬j.ticket x t) :
    only_sync (fun i => j.markAt x (g.date i)) g.date j.M.P.upper n := by
  intro i l date moved
  have k : i < g.n := by omega
  rw [←h,g.last] at date
  intro cold
  exact none _ (g.point k).2.1 date (j.ticket_from (g:=g) c k moved cold)

/-- One observation, anywhere on the grid, determines the two
addresses and the common color on the entire active pair. -/
theorem fit_any (g : PairGrid j.A.h x y a b) (f : funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b) (ki : i ≤ g.n)
    (contact : siblings (j.occupant x (g.date i)) (j.occupant y (g.date i)) dir)
    (h : n ≤ g.n) :
    Matched (j.markAt x (g.date n)).toCell (j.markAt y (g.date n)).toCell dir := by
  have w := g.point ki
  have old := j.open_match (left.live _ ⟨w.1,w.2.1⟩) (right.live _ ⟨w.1,w.2.1⟩) contact
  have v := g.point h
  refine ⟨j.registered (left.live _ ⟨v.1,v.2.1⟩),j.registered (right.live _ ⟨v.1,v.2.1⟩),?_,?_⟩
  · have o := old.next
    rw [j.stored f left w.1 w.2.1,j.stored f right w.1 w.2.1] at o
    rw [j.stored f left v.1 v.2.1,j.stored f right v.1 v.2.1]
    exact o
  have o := old.fit
  have y := (j.earlier_bit g left j.retained ki).symm.trans
    (o.trans (j.earlier_bit g.swap right j.retained ki))
  exact (j.earlier_bit g left j.retained h).trans (y.trans (j.earlier_bit g.swap right j.retained h).symm)

/-- The last linked left neighborhood can be arbitrarily
short. A split after it needs a paid change in the last dwell. -/
theorem keeps_recent (f : funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A (Gap15.near j.A x dir) a b)
    (time : a+2*j.M.P.upper ≤ b)
    (before : ∃ v, a ≤ v ∧ v < b ∧ ∀ z ∈ Set.Ico v b, j.contact x dir z)
    (none : ∀ t, t ≤ b → b < t+j.M.P.upper → ¬j.ticket x t)
    (noneY : ∀ t, t ≤ b → b < t+j.M.P.upper → ¬j.ticket (Gap15.near j.A x dir) t) :
    j.contact x dir b := by
  let y := Gap15.near j.A x dir
  obtain ⟨v,av,vb,prev⟩ := before
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x y left.first
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (show g.n ≠ 0 from by
    intro e
    exact (av.trans_lt vb).ne (g.first.symm.trans ((congrArg g.date e).symm.trans g.last)))
  change g.n = n+1 at k
  have hn : n < g.n := by omega
  have final : g.date (n+1) = b := by rw [←k,g.last]
  have nb : g.date n < b := (g.strict n g.n hn le_rfl).trans_eq g.last
  let z := max v (g.date n)
  have zb := max_lt vb nb
  have link := prev z ⟨le_max_left _ _,zb⟩
  have old : j.contact x dir (g.date n) := by
    refine (j.local_contact z (g.date n) ?_ ?_).mp link
    · exact g.seen j.ground.regular.right j.ground.regular.finite hn (le_max_right _ _) (by rwa [final])
    · exact g.swap.seen j.ground.regular.right j.ground.regular.finite hn (le_max_right _ _) (zb.trans_eq final.symm)
  have f1 := j.warm_grid g (r:=dir) rfl f left right
    (fun _ h => j.fit_any g f left right hn.le old h)
  have f2 := j.warm_grid g.swap (r:=!dir) (Gap15.back_site _ _ _) f right left
    (fun _ h => j.fit_any g.swap f right left hn.le (swap _ _ dir old) h)
  simp only [PairGrid.swap] at f2
  rw [k] at f1 f2
  have done := late_links f1 f2 (fun _ _ l _ => g.increasing l) (j.M.P.pos.trans_le j.M.P.ordered)
    (by rw [g.first,final]; exact time) (j.left_sync g left k none) (j.left_sync g.swap right k noneY) old
  change j.contact x dir (g.date (n+1)) at done
  rwa [final] at done

end Stage

end
end Gacs.Paper.Frontier
