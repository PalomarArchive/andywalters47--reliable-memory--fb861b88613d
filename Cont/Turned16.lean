module

public import Cont.Turned15

/-! **The retire bit of the row** (the part `plain` of `Hush`), one call and one date.

The new bit of a surviving cell is: the old bit at a Finish; the decision of the program at the age `process` of a member;
else `headDoom`, which is the old bit, or false, or `fieldBit doomTrack`. `fieldBit` returns the old bit of the centre unless
a side grants (`grantsBit`), and a side grants only if the centre and that side are members, adjacent and siblings, and the
centre is not the end cell on that side (`grants_inner`). So

* an arm cell keeps its bit at every age (no condition on its age is needed),
* a member takes a bit only from a member of its own row, never from outside the row (no end condition is needed),
* the only other source is the decision at age `process`.

`plain_call`: one call. `Row.plain_step`: one date of a position of the row: the bit stays false if the bits of the row
were false over the last upper dwell and a member is below the age `process`. No bound by Q on the ages is needed. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- A side which grants a field bit is an adjacent member, and the centre is a member which is no end cell on that side. -/
theorem grants_inner {pick : Control.D s → Track Bool} {dir : Bool} (g : grantsBit i pick dir) :
    i.adjacent dir = true ∧ i.center.2.kind = .member ∧ (i.side dir).2.kind = .member ∧
      ¬endCell dir (cells i).center.toHead :=
  ⟨g.1.1.1.1,g.1.2.1,g.1.2.2,g.1.1.2⟩

/-- **One call keeps the retire bit false**, if no side which grants shows it and the call is not the decision. -/
theorem plain_call (f : Follows i d) (l : i.center.2.kind.live) (lv : d.kind.live)
    (c0 : (cells i).center.doomed = false) (nd : ¬decision i)
    (side : ∀ dir, grantsBit i doomTrack dir → (i.side dir).2.core.val.doomed = false) : d.repair.doomed = false := by
  obtain ⟨_,h⟩ := f.survivor l lv
  have head := f.head lv.1
  rcases h with ⟨_,eq⟩|⟨_,_,eq⟩
  · rw [eq] at head
    have dm : d.repair.doomed = (if decision i then i.center.2.result.doomed else headDoom i) :=
      (congrArg Head.doomed head :)
    rw [dm,ite_eq_right nd]
    unfold headDoom
    split_ifs
    · unfold fieldBit
      split_ifs with g1 g2
      · exact side false g1
      · exact side true g2
      · exact c0
    · rfl
    · exact c0
  · rw [eq] at head
    have dm : d.repair.doomed = (cells i).center.doomed := (congrArg Head.doomed head :)
    rw [dm]
    exact c0

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n i : ℕ} {D : Bool}

/-- **One date keeps the retire bit of a position false.** -/
theorem Row.plain_step (R : Row j z a N D) (late : highN j.s ≤ n) (nN : n+1 ≤ N)
    (lx : tArm j z a N D i n ∨ tMem j z a N D i n) (ly : liveAt j z (spot j D i) (date a (n+1)))
    (young : tMem j z a N D i n → tAge j z a D i n < j.s.process)
    (old : ∀ k q, k < j.s.Q → q ≤ n → n < q+highN j.s → (cellAt j z a D k q).doomed = false) :
    (cellAt j z a D i (n+1)).doomed = false := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have iQ : i < j.s.Q := lx.elim (fun x => x.1) (fun x => x.1)
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  by_cases ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
  · have := old i n iQ le_rfl (by omega)
    unfold cellAt atCell at this ⊢
    rw [ch]
    exact this
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ nN ch ly
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i q := cell_same st
  have hn : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i n := by
    change atCell j.A ⟨pt j z (spot j D i),u⟩ = atCell j.A ⟨pt j z (spot j D i),date a n⟩
    unfold atCell
    rw [same]
  have lu : liveAt j z (spot j D i) u := by
    unfold liveAt
    rw [same]
    exact lx.elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  have l : (j.readControl (pt j z (spot j D i)) u).center.2.kind.live := lu
  have lv : (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind.live := ly
  refine plain_call f l lv (by rw [hc]; exact old i q iQ qn nq) (fun dc => ?_) fun dir g => ?_
  · have km : (cells (j.readControl (pt j z (spot j D i)) u)).center.kind = .member := dc.2.2
    have ag : (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val = j.s.process := dc.1
    rw [hn] at km ag
    rcases lx with x|x
    · exact Kind.noConfusion (km.symm.trans x.2.2.1)
    · have := young x
      have ag' : tAge j z a D i n = j.s.process := ag
      omega
  · obtain ⟨adj,cm,_,ne⟩ := grants_inner g
    have xu : claim j z (spot j D i) u := by
      rcases lx with x|x
      · have km : (cells (j.readControl (pt j z (spot j D i)) u)).center.kind = .member := cm
        rw [hn] at km
        exact Kind.noConfusion (km.symm.trans x.2.2.1)
      · exact (claim_congr same).mpr x.2.2
    have inn : SteadyBirth.inner j (spot j D i) dir := by
      by_contra no
      exact ne ((end_iff xu k0 kQ).mpr no)
    have nb := (Stage.nearby (j := j) (x := pt j z (spot j D i)) (t := u) (i := dir) adj).2
    have m0 : 0 ≤ mate (spot j D i) dir ∧ mate (spot j D i) dir < j.s.Q := by
      cases dir <;> simp only [SteadyBirth.inner,mate,Bool.false_eq_true,ite_false,ite_true] at inn ⊢ <;> omega
    obtain ⟨i',iQ',e⟩ := spot_onto (j := j) m0.1 m0.2 D
    have o := old i' q iQ' qn nq
    have sd : ((j.readControl (pt j z (spot j D i)) u).side dir).2 = j.data (Gap15.near j.A (pt j z (spot j D i)) dir) u := nb
    rw [sd,near_mate,← e]
    have cs : atCell j.A ⟨pt j z (spot j D i'),u⟩ = atCell j.A ⟨pt j z (spot j D i'),date a q⟩ := cell_same st
    have : (atCell j.A ⟨pt j z (spot j D i'),u⟩).doomed = false := by rw [cs]; exact o
    exact this

end
end Gacs.Paper.SteadyBirth
