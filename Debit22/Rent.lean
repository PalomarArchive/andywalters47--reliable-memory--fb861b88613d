module

public import Debit22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Rent
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Control
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {s : Level} {k : ℕ}

theorem away (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    reserve s < s.process ∧ s.process + reserve s < s.U := by
  have hi : 10^16 ≤ s.plan.R := (by decide : 10^16 ≤ Lift21.wideEnough).trans room
  have q := (stages s).1
  have p : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have l : 10^16 ≤ s.plan.R*s.next.P := hi.trans (Nat.le_mul_of_pos_right _ p)
  have h := Nat.mul_le_mul_right s.Q l
  have k := Nat.mul_le_mul_right s.Q (l.trans (show s.plan.R*s.next.P ≤ s.plan.K*s.plan.R*s.next.P by
    simpa [mul_assoc] using Nat.le_mul_of_pos_left (s.plan.R*s.next.P) s.plan.positive))
  unfold reserve Level.U Level.stop Level.growing Level.process at *
  omega

theorem step (j : MachineStage g) {i : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (f : Control.Follows i z) (cap : k < reserve j.s)
    (mem : z.kind = .member) (flag : z.core.val.doomed = true)
    (close : Stage.edgeAge k z.core.val.age) :
    nearMark i ∨ (i.center.2.kind = .member ∧ i.center.2.core.val.addr = z.core.val.addr ∧
      i.center.2.core.val.doomed = true ∧ Stage.edgeAge (k+1) i.center.2.core.val.age) := by
  have occ : z.kind.live := by rw [mem]; trivial
  by_cases blank : i.center.2.kind = .vac
  · exact False.elim (Kind.noConfusion ((f.fresh blank occ.1).1.symm.trans mem))
  by_cases asleep : i.center.2.kind = .latent
  · left; left
    refine ⟨asleep,?_⟩
    have h := f.head occ.1
    have live : (change i).kind = .member := f.kind.symm.trans mem
    have each {w : Edit j.s} (l : Control.Wake i w) (m : w.kind = .member)
        (head : z.repair.toHead = w.core.val.toHead) :
        ∃ d, Seventeen.offer (Control.read i) d ∧ (i.side d).2.core.val.doomed = true ∧
          Stage.edgeAge (reserve j.s) (i.side d).2.core.val.age := by
      cases l with
      | hold => exact False.elim (Kind.noConfusion (asleep.symm.trans m))
      | member d q _ _ =>
        have age := congrArg Head.age head
        change z.core.val.age = (i.side d).2.core.val.age at age
        have fate := congrArg Head.doomed head
        change z.core.val.doomed = (animate (cells i).center ((cells i).side d) .member (memberAddr i d q)).doomed at fate
        have given := animate_member _ _ (fate.symm.trans flag)
        have src : (i.side d).2.core.val.doomed = true := by
          have h := fate.symm.trans flag
          change (if Kind.member = Kind.member then ((cells i).side d).doomed && decide (marksPass j.s ((cells i).side d).age.val)
            else ((cells i).side d).doomed) = true at h
          rw [ite_eq_left rfl] at h
          exact (Bool.and_eq_true_iff.mp h).1
        refine ⟨d,q,src,?_⟩
        rw [←age]; unfold Stage.edgeAge at *;omega
      | expand d k addr _ v _ _ _ =>
        change k = .member at m
        rcases v with ⟨z,_⟩|⟨g,z,_⟩
        · exact False.elim (Kind.noConfusion (z.symm.trans m))
        cases g <;> exact False.elim (Kind.noConfusion (z.symm.trans m))
      | _ => cases m
    exact each (Control.change_latent i f.clean asleep) live h
  have life : i.center.2.kind.live := ⟨blank,asleep⟩
  have hd := f.head occ.1
  have fate := congrArg Head.doomed hd
  have mode := f.kind
  rcases (f.survivor life occ).2 with ⟨_,d⟩ | ⟨_,safe,d⟩
  · rw [d] at mode fate hd
    have orig : i.center.2.kind = .member := mode.symm.trans mem
    have age := Stage.stays_edge close (Stage.reverse_amount (j.unit_on f orig mem))
    by_cases was : i.center.2.core.val.doomed = true
    · exact .inr ⟨orig,(congrArg Head.addr hd).symm,was,age⟩
    left;right
    have old := Bool.eq_false_iff.mpr was
    have bounded : Stage.edgeAge (reserve j.s) (cells i).center.age := by
      change Stage.edgeAge (k+1) (cells i).center.age at age
      unfold Stage.edgeAge at *; omega
    have notNow : ¬Control.decision i := by
      rintro ⟨eq,_⟩
      have limit := away j.s (Assembly.receiver.room g)
      unfold Stage.edgeAge at bounded
      rw [eq] at bounded; omega
    change z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i at fate
    rw [ite_eq_right notNow] at fate
    have now := headDoom_true i (fate.symm.trans flag)
    have donor := Stage.Ballot.donor (input:=i) (fun e => was (e.symm.trans now))
    obtain ⟨d,gift,value⟩ := donor.2
    exact ⟨orig,old,donor.1,bounded,d,gift,value.trans now⟩
  rw [d] at fate
  exact (safe (.inl (fate.symm.trans flag))).elim

theorem actual {x : ℤ} {u v : Time} (read : PhysicalRead j.A x u v)
    (cap : k < reserve j.s) (mem : member j.A x v) (flag : (j.data x v).core.val.doomed = true)
    (close : Stage.edgeAge k (j.data x v).core.val.age) :
    nearMark (j.readControl x u) ∨ (member j.A x u ∧ (j.data x u).core.val.addr = (j.data x v).core.val.addr ∧
      (j.data x u).core.val.doomed = true ∧ Stage.edgeAge (k+1) (j.data x u).core.val.age) :=
  step j (i:=j.readControl x u) (z:=j.data x v)
    (j.physical (atTime j.h u) x (j.h x v) read.called) cap mem flag close

end
end Gacs.Paper.Frontier.Cradle.Glass.Rent
