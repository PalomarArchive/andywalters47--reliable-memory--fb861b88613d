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

/-- A surviving germ has the same role and raw address throughout
its preceding life. No Finish output can be a germ. -/
theorem raw_before {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {u : Time} (law : Table A) (h : Locus.Holding A x u t)
    (germ : (atCell A ⟨x,t⟩).kind = .germ) :
    (atCell A ⟨x,u⟩).kind = .germ ∧ (atCell A ⟨x,u⟩).addr = (atCell A ⟨x,t⟩).addr := by
  have back (n : ℕ) (p : n ≤ h.n) (old : (A.F (h.letters n)).kind = .germ) :
      (A.F (h.letters 0)).kind = .germ ∧
      (A.F (h.letters 0)).addr = (A.F (h.letters n)).addr := by
    induction n with
    | zero => exact ⟨old,rfl⟩
    | succ n ih =>
      rcases law.switch _ _ (h.move n p) with same|cut
      · obtain ⟨k,a0⟩ := ih (by omega) (same.1.trans old)
        exact ⟨k,a0.trans same.2⟩
      have z := congrArg Prod.fst cut.2
      change (finishPiece _).1 = (A.F (h.letters (n+1))).kind at z
      rw [old] at z
      unfold finishPiece at z
      split at z
      · contradiction
      split at z
      · contradiction
      grind
  unfold atCell at germ ⊢
  rw [←h.first,←h.last]
  rw [←h.last] at germ
  exact back _ le_rfl germ

theorem raw_hop {x : ℤ} {u : Time} {m : ℕ}
    (qt : Quiet j.s j.L j.h x a t) (ready : 2*j.s.high ≤ a)
    (past : a+j.s.high < u) (before : u+533*j.s.high = t)
    (tv : t ≤ e.v) (window : e.v ≤ a+reachSpan j.s)
    (stock : Mature (atCell j.A ⟨x,t⟩) m) (limit : m+802 ≤ lossJ j.s)
    (germ : (atCell j.A ⟨x,t⟩).kind = .germ)
    (edge : (atCell j.A ⟨x,t⟩).addr.val ≠ germEnd j.s d) :
    ∃ v ∈ Set.Icc u t,
      let old := atCell j.A ⟨Gap15.near j.A x d,v⟩
      Mature old (m+802) ∧ old.kind = .germ ∧
        old.addr.val = (atCell j.A ⟨x,t⟩).addr.val + sign d := by
  let A := j.A
  change m+802 ≤ lossJ (atLevel (Assembly.receiver.design g).base j.n) at limit
  have c := j.quiet_column qt ready
  have law := j.table (Ridge.Sprout.funds j)
  have span := tv.trans window
  have past' : a+j.A.M.P.upper < u := past
  have seen : ∀ v ∈ Set.Icc u t, viewed j.A x v :=
    fun _ k => j.quiet_see qt ready (le_self_add.trans (past.le.trans k.1)) k.2
  let b := u+266*j.s.high
  have right : b+267*j.s.high = t := by
    unfold b
    rw [add_assoc,←add_mul,show (266:Time)+267 = 533 by norm_num,before]
  have bt : b ≤ t := le_self_add.trans right.le
  have prev (w) (p : w ∈ Set.Icc u b) :
      Mature (atCell j.A ⟨x,w⟩) (m+801) :=
    (c.earlier law j.orders span stock (by omega) (past'.trans_le p.1)
      (p.2.trans bt) (before.ge.trans (add_le_add_left p.1 _)) (seen _ ⟨p.1,p.2.trans bt⟩)).1
  have good : IntervalChecks A.M A.h x u b := by
    refine ⟨c.ground.tests,c.ground.regular.right,c.ground.regular.finite,
      fun v l h => (c.ground.letters _ (prev v ⟨l,h⟩).live).1,fun v l h => ?_⟩
    exact (seen v ⟨l,h.trans bt⟩ v le_rfl (lt_add_of_pos_right _ (by
      rw [c.high]; exact (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1))).2
  obtain ⟨v,l,r,off⟩ := (actualPurge j).interrupt good (by rfl)
  have vt := r.trans bt
  have age := prev v ⟨l,r⟩
  have intact := c.old_unbroken law j.orders span stock (by omega)
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,t⟩) vt
    (fun w z => c.old_live intact ((past'.trans_le l).trans_le z.1) z.2 law stock.live)
    (past'.trans_le l) le_rfl (seen v ⟨l,vt⟩) span
  have raw := raw_before law h germ
  have high := age.age
  have cost := law.budget.cover
  have comp := law.budget.retrieved
  have free : ¬protectedNow (atCell j.A ⟨x,v⟩) d := by
    rintro (k|⟨_,q⟩|⟨⟨_,k⟩,_⟩|⟨_,_,q⟩)
    · exact age.former k.1
    · rcases q with ⟨_,q⟩|⟨_,q⟩ <;> omega
    · rw [raw.1] at k; contradiction
    rw [raw.2] at q
    exact edge (q.resolve_left (by omega))
  have act : supportsAt (neighborsAt j.A x v) d := by
    by_contra no
    exact off ⟨d,⟨age.live,no,free⟩,Or.inr (.inl age.former)⟩
  have eq := c.precut law j.orders (realClock j) span stock (by omega)
    (past'.trans_le l) ((add_le_add_left r _).trans right.le)
    (before.ge.trans (add_le_add_left l _)) (fun w k => seen w ⟨l.trans k.1,k.2⟩)
  have link := (contact act).1
  rcases link.2.2.1 with same|cut
  · have raw' := same.2.2.1.mp raw.1
    refine ⟨v,⟨l,vt⟩,⟨link.2.1,by rw [raw'];decide,?_⟩,raw',?_⟩
    · rcases same.1 with ⟨_,lo,hi⟩|⟨_,lo,hi⟩ <;> omega
    rw [same.2.1,raw.2]
  rcases cut.crossing with ⟨_,k,_⟩|⟨_,_,k⟩
  · omega
  exact False.elim (eq k)
end
end Gacs.Paper.Frontier.Cradle.Glass
