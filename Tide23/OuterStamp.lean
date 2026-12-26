module

public import Centre22.Result
public import Gacs.Paper.Gap15.TwoInspections
public import Gacs.Paper.Gap15.TwoCollars

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

/-- Matching modular addresses do not suffice. A displaced germ
cannot turn into a member at the other origin before retiring. -/
theorem outer_stamp {a t : Time} {y : ℤ} {i : ℕ}
    (ready : 2*j.s.high ≤ a) (before : a+2*j.s.high+3*halfRead j.s ≤ e.v)
    (span : e.v ≤ a+reachSpan j.s) (site : i < j.s.Q)
    (pre : ∀ p, 25*|p-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h p a e.v)
    (outer : ∀ k < j.s.Q, ∀ u ∈ Set.Icc a (a+2*j.s.high),
      let m := atCell j.A ⟨Nineteen.place j.s y k,u⟩
      m.kind = .germ ∧ ¬innerAddr j.s m.addr.val)
    (late : e.v ≤ t+halfRead j.s) (tv : t < e.v) :
    ¬standing j.r j.h y t := by
  rintro ⟨_,_,_,v,⟨vt,recent,cand,_⟩,_⟩
  rw [two_halves] at recent
  have cv : a+2*j.s.high ≤ v := by rify at before recent late ⊢;linarith only [before,recent,late]
  have av := le_self_add.trans cv
  have vv := vt.trans tv.le
  have dur := vv.trans span
  have f := Ridge.Sprout.funds j
  have scan : ∀ z, 25*|z-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) →
      Column j.A z a v := fun z near => j.quiet_column ((pre z near).inside le_rfl vv) ready
  have here := Ridge.Sprout.stamped cand.2.2 site
  obtain ⟨k,h⟩ := rooted (j.protocol f) j.clearClock j.orders scan here av dur
  have off := k.inside dur
  obtain ⟨n,nq,addr⟩ := Splice.spot k.mem
  have cell (u) (date : u ∈ Set.Icc a (a+2*j.s.high)) :
      (atCell j.A ⟨k.old.x,u⟩).kind = .germ ∧ ¬innerAddr j.s (atCell j.A ⟨k.old.x,u⟩).addr.val := by
    rw [addr]
    exact outer n nq u date
  have prior : a+2*j.s.high ≤ k.old.t := by
    by_contra! l
    have m := (cell _ ⟨k.dates.1,l.le⟩).1
    have n := m.symm.trans k.mem.2
    contradiction
  have wait : a+j.s.high < a+2*j.s.high := by
    rw [two_mul];exact add_lt_add_right (lt_add_of_pos_right _ (Damage.positive j.s)) _
  have c := scan k.old.x off
  have holds := initial_segment (c.short k.dates.2) (j.table f) h k.mem wait prior
  have view := j.quiet_see (pre k.old.x off) ready le_self_add (cv.trans vv)
  obtain ⟨run⟩ := c.lifetime (z':=k.old) prior holds.2.2 wait k.dates.2 view dur
  obtain ⟨germ,out⟩ := cell _ ⟨le_self_add,le_rfl⟩
  have old : (atCell j.A ⟨k.old.x,a+2*j.s.high⟩).kind ≠ .member := by rw [germ];decide
  rcases run.prior_role (j.table f) old k.mem.2 with on|⟨side,growth⟩
  · exact out on.2
  have impossible := germ.symm.trans growth
  contradiction

end
end Gacs.Paper.Frontier.Cradle.Glass
