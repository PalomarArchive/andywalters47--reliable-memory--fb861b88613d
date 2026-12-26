module

public import Gacs.Paper.S17.GrantLine

/-! G → F. Once older nonmember stock is excluded, each unbroken column and each real grant has a continuous same-origin member suffix. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- A pitch occupied continuously by members of a fixed
grant class, including both indicated endpoints. -/
def family (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a : Time) (i q : ℕ) (u t : Time) :=
  ∀ w ∈ Set.Icc u t, Heir p r o a i w q

theorem geared (s : Level) (a : Time) : startRim s a < beginRim s a :=
  le_self_add.trans_lt (warmRim s a).2

namespace RimTests
variable (w : RimTests A o y j a b) (d : Protocol p)
include w d

/-- Each surviving initial column at late dates has always
been a member since the accounting warm-up. An older occupant
of another kind would be forced into the excluded age range. -/
theorem oldMember (cnt : i ≤ 120)
    (early : beginRim s a ≤ u) (past : u ≤ t) (done : t ≤ b)
    (member : belonging A o ((ray s y j).place i) t)
    (whole : Column.unbroken A ((ray s y j).place i) (startRim s a) t) :
    belonging A o ((ray s y j).place i) u := by
  let x := (ray s y j).place i
  have h := initial_segment (w.scan cnt done) d.table whole member
    ((warmRim s a).2.trans_le early) past
  have col := w.columns i cnt
  have before := ((warmRim s a).1.trans (geared s a)).trans_le early
  have au := le_self_add.trans before.le
  have seen := w.see i cnt u ⟨au,past.trans done⟩
  have seen' := w.see i cnt t ⟨au.trans past,done⟩
  rw [← col.high] at before
  by_cases mem : (atCell A ⟨x,u⟩).kind = .member
  · exact (h.current col d.table before done seen' seen mem).1
  obtain ⟨hold⟩ := h.history col before done seen w.short
  have old := hold.old d.table mem member.2
  exact (w.older i cnt u ⟨(geared s a).le.trans early,past.trans done⟩
    (h.colony col d.table before done seen')
    ⟨h.2.2 _ ⟨le_rfl,past⟩,mem,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim

/-- At a queried coordinate the present grant line either
already stretched back through the whole interval, or a real
inward member in the same class was eligible less than an upper
dwell before a new activation in that interval. -/
theorem priorOrGift (clock : ClearClock p Boundary.clearDelay) (k : i ≤ 75)
    (early : beginRim s a ≤ u) (upto : t ≤ b)
    (c : Heir p (ray s y j) o (startRim s a) i t q) :
    family p (ray s y j) o (startRim s a) i q u t ∨
    ∃ v, v < t ∧ u < v+s.high ∧
      Heir p (ray s y j) o (startRim s a) (i+1) v q ∧
      (p.repair (A.h ((ray s y j).place (i+1)) v)).decaying = false := by
  have cnt : i ≤ 120 := by omega
  cases c with
  | old date mem whole =>
    exact Or.inl (fun z h => .old ((geared s a).trans_le (early.trans h.1))
      (w.oldMember d cnt (early.trans h.1) h.2 upto mem whole)
      (fun t r => whole t ⟨r.1,r.2.trans h.2⟩))
  | @child _ q _ v z e fix broken price prev =>
    rcases lt_or_ge u z with l|l
    · have moved := (e.grant.issued (e.kept z ⟨le_rfl,e.latest⟩).2 d.heal).2.2.1
      rw [show (ray s y j).side = j from rfl,w.back] at moved
      have ready := e.early
      rw [(w.columns i cnt).high] at ready
      exact Or.inr ⟨v,e.prior.trans_le e.latest,l.trans ready,prev,moved.2.2.2.2.1⟩
    left
    intro f h
    have age := l.trans h.1
    have piece := e.earlier age h.2
    have intact : ¬Column.unbroken A ((ray s y j).place i) (startRim s a) f := by
      intro same
      apply broken
      intro m r g
      rcases le_total m f with ht|ht
      · exact same m ⟨r.1,ht⟩ g
      rw [(e.kept m ⟨age.trans ht,r.2⟩).2]
      trivial
    refine .child piece fix intact ?_ prev
    exact w.debit d clock cnt (h.2.trans upto) piece

end RimTests

end
end Gacs.Paper.Seventeen.Locus
