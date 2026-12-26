module

public import Cont.Root
public import Gacs.Paper.Gap15.RimStrip
public import Gacs.Paper.S17.WholePort
public import Gacs.Paper.S17.ClockRead
public import Gacs.Paper.S17.ClockContact
public import Gacs.Paper.S17.Stay
public import Gacs.Paper.S14.Recent

/-! **The root on the stage.** On a strip of whole rows (`RimStrip`: the rows are whole member rows, each pitch has its direct
guard, the pivot age is below the cut) every switch of a pitch is a whole-row call of the installed step. So from two dwells
after the start of the strip no member of the row is dying, and from the fourth dwell after the end member has entered its
growth ages with its growth flag, it carries every field of `Ready` which a call writes. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15
open Gacs.Paper.Frontier
open scoped Classical ENNReal
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {pivot n : ℕ}

/-- **Each switch of a pitch, one dwell inside the strip, is a call on a whole row.** -/
theorem strip_call (st : j.RimStrip o lo hi pivot) (on : n < j.s.Q) {t : Time} (l : lo+j.M.P.upper ≤ t) (th : t ≤ hi)
    (sw : switch j.h (Nineteen.place j.s o n) t) :
    ∃ u, lo < u ∧ u < t ∧ t < u+j.M.P.upper ∧
      (∀ w, u ≤ w → w < t → j.h (Nineteen.place j.s o n) w = j.h (Nineteen.place j.s o n) u) ∧
      members j.r j.h o u ∧ Fourteen.guard j.M j.h (Nineteen.place j.s o n) u true ∧
      Control.Follows (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h u) (Nineteen.place j.s o n))))
        (j.cell (j.h (Nineteen.place j.s o n) t)).2 := by
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have lt : lo < t := (lt_add_of_pos_right _ pos).trans_le l
  have run : MemberRun j.A (Nineteen.place j.s o n) lo hi :=
    ⟨j.ground,lt.le.trans th,fun v h => ((st.rows v h).2.2 _ on).2,fun v h => st.safe _ on _ h⟩
  obtain ⟨u,rd⟩ := run.read_switch lt th sw
  have ul : lo < u := lt_of_add_lt_add_right (l.trans_lt rd.short)
  have ud : u ∈ Set.Icc lo hi := ⟨ul.le,rd.before.le.trans th⟩
  exact ⟨u,ul,rd.before,rd.short,rd.held,st.rows u ud,st.safe _ on _ ud,j.physical _ _ _ rd.called⟩

/-- **What every switch after c writes holds from one dwell after c.** -/
theorem strip_holds (st : j.RimStrip o lo hi pivot) (on : n < j.s.Q) {P : j.L.S → Prop} {c e : Time} (lc : lo ≤ c) (eh : e ≤ hi)
    (step : ∀ t, c < t → t ≤ e → switch j.h (Nineteen.place j.s o n) t → P (j.h (Nineteen.place j.s o n) t))
    {q : Time} (cq : c+j.M.P.upper ≤ q) (qe : q ≤ e) : P (j.h (Nineteen.place j.s o n) q) := by
  have up : Fourteen.up j.M j.h (Nineteen.place j.s o n) q := fun u uq h =>
    ((st.rows u ⟨lc.trans (le_of_add_le_add_right (cq.trans h)),uq.trans (qe.trans eh)⟩).2.2 n on).1
  have ob : Fourteen.observed j.M j.h (Nineteen.place j.s o n) q := fun v vq h =>
    st.safe _ on _ ⟨lc.trans (le_of_add_le_add_right (cq.trans h.le)),vq.trans (qe.trans eh)⟩
  obtain ⟨v,vq,qv,sw⟩ := Fourteen.last_switch j.ground.tests up ob (le_add_self.trans cq)
  have cv : c < v := lt_of_add_lt_add_right (cq.trans_lt qv)
  by_contra no
  obtain ⟨b,vb,bq,sb,nb,_⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite vq
    (step v cv (vq.trans qe) sw) no
  exact nb (step b (cv.trans vb) (bq.trans qe) sb)

/-- **No member of the row is dying** from two dwells after the start of the strip. -/
theorem strip_calm (st : j.RimStrip o lo hi pivot) (on : n < j.s.Q) {q : Time} (l : lo+2*j.M.P.upper ≤ q) (qh : q ≤ hi) :
    (j.cell (j.h (Nineteen.place j.s o n) q)).2.death.dying = false := by
  refine strip_holds st on (P := fun z => (j.cell z).2.death.dying = false) (c := lo+j.M.P.upper) (e := hi)
    le_self_add le_rfl (fun t ct th sw => ?_) (by rw [add_assoc,←two_mul]; exact l) qh
  obtain ⟨u,ul,ut,_,_,row,g,f⟩ := strip_call st on ct.le th sw
  have links := j.whole_read on row g
  have m : (j.cell (j.h (Nineteen.place j.s o n) u)).2.kind = .member := (row.2.2 n on).2
  have young := whole_early row st.inside on (st.low u ⟨ul.le,ut.trans_le th⟩)
  refine (calm_call f m links ?_).2
  have y : (j.cell (j.h (Nineteen.place j.s o n) u)).2.core.val.age.val+1 < j.s.U-1 := young
  intro c
  have c' : (j.cell (j.h (Nineteen.place j.s o n) u)).2.core.val.age.val = j.s.U-1 := c
  omega

/-- What the pitch n reads at the date u. -/
abbrev seenAt (j : Stage D δ) (o : ℤ) (n : ℕ) (u : Time) : Ten.Input (Control.S j.s) :=
  j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h u) (Nineteen.place j.s o n)))

/-- **The input of the end pitch n toward k**, whose inner neighbour is the pitch n', at a date from two dwells after the
start of the strip: whole-row ports, a member at the end address, an inner neighbour which is not dying. -/
theorem strip_input (st : j.RimStrip o lo hi pivot) (k : Bool) {n' : ℕ} (on : n < j.s.Q) (on' : n' < j.s.Q)
    (en : (n:ℤ) = endAddr j.s k) (nb : Gap15.near j.A (Nineteen.place j.s o n) (!k) = Nineteen.place j.s o n')
    {u : Time} (lu : lo+2*j.M.P.upper ≤ u) (uh : u ≤ hi) :
    Stage.innerPorts (seenAt j o n u) ∧ (seenAt j o n u).center.2.kind = .member ∧
      (front (seenAt j o n u)).center.addr.val = endAddr j.s k ∧ ((seenAt j o n u).side (!k)).2.death.dying = false := by
  have ud : u ∈ Set.Icc lo hi := ⟨le_self_add.trans lu,uh⟩
  have row := st.rows u ud
  have g := st.safe _ on _ ud
  have links := j.whole_read on row g
  have m : (j.cell (j.h (Nineteen.place j.s o n) u)).2.kind = .member := (row.2.2 n on).2
  have idx : index (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).toHead = (n:ℤ) := row.1.2 n on
  have legal : Twelve.legal (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).toHead := Control.legal_actor _
  have addr : (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).addr.val = endAddr j.s k := by
    have inn : innerAddr j.s (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).addr := by
      have m' : (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).kind = .member := m
      simpa only [Twelve.legal,m'] using legal
    rw [←en,←idx]
    unfold index
    exact (Int.emod_eq_of_lt inn.1 inn.2).symm
  have peer : Seventeen.member j.A (Gap15.near j.A (Nineteen.place j.s o n) (!k)) u := by
    rw [nb]; exact (row.2.2 n' on').2
  have see := j.contact_at (r := !k) (row.2.2 n on).2 peer g
  refine ⟨links,m,addr,?_⟩
  refine (congrArg (fun v : Control.S j.s => v.2.death.dying) see.2).trans ?_
  have e' : j.A.h (Gap15.near j.A (Nineteen.place j.s o n) (!k)) u = j.h (Nineteen.place j.s o n') u := by
    rw [nb]; rfl
  change (j.cell (j.A.h (Gap15.near j.A (Nineteen.place j.s o n) (!k)) u)).2.death.dying = false
  rw [e']
  exact strip_calm st on' lu uh

/-- **Each word which the end pitch can write** from a date in its growth ages with its flag: a member with the growth wish. -/
theorem strip_word (st : j.RimStrip o lo hi pivot) (k : Bool) {n' : ℕ} (on : n < j.s.Q) (on' : n' < j.s.Q)
    (en : (n:ℤ) = endAddr j.s k) (nb : Gap15.near j.A (Nineteen.place j.s o n) (!k) = Nineteen.place j.s o n')
    {u : Time} (lu : lo+2*j.M.P.upper ≤ u) (uh : u ≤ hi)
    (a1 : growAt j.s < (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).age.val)
    (a2 : (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).age.val ≤ stopAt j.s)
    (a3 : (Control.actor (j.cell (j.h (Nineteen.place j.s o n) u))).growing k = true)
    {d : Control.D j.s} (f : Control.Follows (seenAt j o n u) d) (b : Bool) : d.kind = .member ∧ Written (b,d) k := by
  obtain ⟨links,m,addr,calm⟩ := strip_input st k on on' en nb lu uh
  exact root_call b f m links addr a1 a2 a3 calm

end
end Gacs.Paper.SteadyBirth
