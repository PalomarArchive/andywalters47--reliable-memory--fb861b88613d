module

public import Cont.Turned3

/-! **The cell outside a cell at the last age follows within three upper dwells.** It is late by `Wave.pass`; one call takes its
counter from 2 to 1, since the cell inside it is past U-2, and the next one is the step to the last age, by `Wave.open_step`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n i : ℕ} {D : Bool}

/-- The calls a late cell at U-2 still needs. -/
def lateWork {s : Level} (D : Bool) (z : Control.D s) : ℕ :=
  if z.kind = .growth D ∧ z.repair.age.val+2 = s.U then min 2 z.marchWait.val else 0

theorem Wave.prompt (w : Wave j z a N D) (W : Watched j z a N) (iQ : i+1 < j.s.Q) (late : highN j.s ≤ n)
    (nN : n+3*highN j.s ≤ N) (full : ∀ k, k < j.s.Q → ∀ q ≤ n+3*highN j.s, tArm j z a N D k q ∨ tMem j z a N D k q)
    (outer : ∀ q, n ≤ q → q ≤ n+3*highN j.s → tArm j z a N D (i+1) q)
    (inner : ∀ q, n ≤ q → q ≤ n+3*highN j.s → tMem j z a N D i q ∨ (tArm j z a N D i q ∧ tAge j z a D i q+1 = j.s.U))
    (x : tArm j z a N D i n) : tAge j z a D (i+1) (n+3*highN j.s)+1 = j.s.U := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have big := (stages j.s).1
  have U4 : 4 ≤ j.s.U := by unfold Level.U; omega
  have top : tAge j z a D i n+1 = j.s.U := ((inner n le_rfl (by omega)).resolve_left (Row.one x)).2
  have lates : ∀ q, n ≤ q → q ≤ n+3*highN j.s → tLate j z a N D (i+1) q := by
    intro q nq
    induction q, nq using Nat.le_induction with
    | base => exact fun _ => w.pass i n iQ ⟨x,.inl top⟩ (outer n le_rfl (by omega))
    | succ q nq ih =>
      intro h
      have l := ih (by omega)
      have y := outer (q+1) (by omega) h
      exact ⟨y,w.keep W (by omega) (fun r rq _ k kQ => full k kQ r (by omega)) (by omega) l y.2.2⟩
  have run := W.runs k0 kQ nN fun r x y => (outer r x y).2.2.live
  have done : lateWork D (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (n+3*highN j.s)))).2 = 0 := by
    refine Fourteen.ready run (work := fun v => lateWork D (j.cell v).2) (N := 2)
      (fun v => by unfold lateWork; split_ifs <;> omega) ?_ ?_
    · intro b zz l r action
      obtain ⟨q,nq,qn,_,st⟩ := grid_of (j := j) l r
      have f : Follows (j.readControl (pt j z (spot j D (i+1))) b) (j.cell zz).2 := j.physical _ _ _ action
      change lateWork D (j.cell zz).2 = 0 ∨
        lateWork D (j.cell zz).2 < lateWork D (j.cell (j.A.h (pt j z (spot j D (i+1))) b)).2
      rw [st]
      rw [read_same st] at f
      by_cases h : (j.cell zz).2.kind = .growth D ∧ (j.cell zz).2.repair.age.val+2 = j.s.U
      swap
      · left
        unfold lateWork
        rw [ite_eq_right h]
      right
      have lq := lates q nq qn
      have g : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.kind = .growth D := lq.1.2.2.1
      have live : (j.cell zz).2.kind.live := by
        rw [h.1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      have out : (j.cell zz).2.kind ≠ .member := by rw [h.1]; exact fun h => Kind.noConfusion h
      have lz := late_keep f g live out lq.2 fun at2 one => w.open_step (fun k kQ => full k kQ q qn) iQ lq.1 at2 one
      obtain ⟨_,lo,hi⟩ : (j.cell zz).2.repair.age.val+2 = j.s.U ∧ 1 ≤ (j.cell zz).2.marchWait.val ∧
          (j.cell zz).2.marchWait.val ≤ 2 := lz.resolve_left fun q => by
          have q : (j.cell zz).2.repair.age.val+1 = j.s.U := q
          have := h.2
          omega
      obtain ⟨at2,how⟩ := after_low f g live out h.2 lo hi
      have lc : lateCell (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2 := lq.2
      have hi' : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.marchWait.val ≤ 2 :=
        (lc.resolve_left fun e => by
          have e : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.repair.age.val+1 = j.s.U := e
          have at2 : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.repair.age.val+2 = j.s.U := at2
          omega).2.2
      have two : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.marchWait.val = 2 := by
        rcases how with h|h <;> omega
      have follow : armFollow (j.readControl (pt j z (spot j D (i+1))) (date a q)) := by
        intro E ge ad gs _ old
        obtain rfl : D = E := Kind.growth.inj (g.symm.trans ge)
        have sd := side_in ad
        rcases inner q nq qn with y|y
        · rw [sd] at gs
          exact Kind.noConfusion ((show (cellAt j z a D i q).kind = .member from y.2.2.1).symm.trans gs)
        · have sc : (cells (j.readControl (pt j z (spot j D (i+1))) (date a q))).side (!D) = cellAt j z a D i q :=
            congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) sd
          rw [sc] at old
          have old' : tAge j z a D i q = j.s.U-2 := old
          have := y.2
          omega
      have e := ((turn_call f g live out at2).1 (by omega)).2
      rw [ite_eq_right (fun q : armHold _ => q.elim (fun h => by have := h.1; omega) fun h => h.2 follow)] at e
      have e1 : lateWork D (j.cell zz).2 = min 2 (j.cell zz).2.marchWait.val := by unfold lateWork; rw [ite_eq_left h]
      have e2 : lateWork D (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a q))).2 =
          min 2 (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.marchWait.val := by
        unfold lateWork
        exact ite_eq_left ⟨g,at2⟩
      rw [e1,e2]
      omega
    · change date a n+(((2:ℕ):Time)+1)*((highN j.s:ℕ):Time) ≤ date a (n+3*highN j.s)
      unfold date
      exact_mod_cast (by omega : a+n+(2+1)*highN j.s ≤ a+(n+3*highN j.s))
  have last := lates (n+3*highN j.s) (by omega) le_rfl
  rcases last.2 with h|⟨h,lo,_⟩
  · exact h
  · unfold lateWork at done
    rw [ite_eq_left ⟨last.1.2.2.1,h⟩] at done
    omega

end
end Gacs.Paper.SteadyBirth
