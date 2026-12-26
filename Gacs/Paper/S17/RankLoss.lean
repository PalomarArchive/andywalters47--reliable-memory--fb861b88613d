module

public import Gacs.Paper.S17.Behind

/-! 17.2 → Crossing.steady. Charge the first loss of a fresh member to the next rank below and recover an actual opposing contact or an age cut. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- The exceptional contact on a paid branch. The original donor is
still a Member when the contact is observed. The lost child was
actually a sibling with this donor up to the recorded loss. -/
def newContact (f : Gap15.Fields A) (Y : Set ℤ) (a t : Time) :=
  ∃ x ∈ Y, ∃ j u v i z, a < v ∧ v < i ∧ z ≤ t ∧ u < v ∧ v < u+A.M.P.upper ∧ JoinedArm f x j u v i ∧
    switch A.h x i ∧ ¬(A.F (A.h x i)).kind.live ∧
    MemberRun A (near A x j) i z ∧ Rejoined A x j i z

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- Turn the lower-rank guarantee into the actual service history of the
donor without requiring any backwards extension of the no-cut interval. -/
theorem tracked (life : LifeRules A p.kill) (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ d) (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) {i : Time} (lost : v < i) (k : i ≤ d)
    (child : ∀ y, v ≤ y → y < i → MemberRun A x v y) : JoinedArm f x j u v i := by
  have main := (r.paid p c cost x₀ m l e T small ind).until (m.before.le.trans lost.le) k
  have start := (m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).1
  have issued := (m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).2.2.1
  have right : ¬endCell (!j) (A.F (A.h (near A x j) u)).toHead := by
    rw [←f.actor]
    exact fun h => issued.2.1 (Or.inl ⟨issued.1,h⟩)
  refine ⟨m.born,m.started,m.before.le,main,child,?_,?_,fun b h l soon =>
    life.calm p.ratio m.born.1 start (child b h l) soon⟩
  · intro y h z
    rcases r.braces p c cost x₀ m l e T small ind (child _ h z) (z.le.trans k) (!j) with s|s
    · exact raw_pair f s.1
    change index (A.F (A.h (near A x j) y)).toHead = _ at s
    rw [(main.until (m.before.le.trans h) z.le).fixed p.table] at s
    exact (right s).elim
  intro y h z
  rcases r.behind p c cost x₀ m l e T small ind h (z.le.trans k) with w₀|w₀
  · exact fun z => z.2.1 (raw_pair f w₀.1)
  intro exposed₀
  have end₀ : endCell j (repairCells (readAt f (near A x j) y)).center.toHead := by
    change endCell j (f.repair (A.h (near A x j) y)).toActor.toHead
    rw [f.actor]
    exact w₀
  have active : (repairCells (readAt f (near A x j) y)).center.kind = .member := by
    change (f.repair (A.h (near A x j) y)).toActor.kind = .member
    rw [f.actor]
    exact main.live _ ⟨m.before.le.trans h,z.le⟩
  exact exposed₀.2.2 (.inl ⟨active,end₀⟩)

/-- A first loss with enough budget one level down forces a real contact.
The donor runs through the timer because its earlier load was strictly
smaller, even when a read and an installation belong to different ranks. -/
theorem contact (positive : positiveArms f) (life : LifeRules A p.kill) (fast : priorityKill f w)
    (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) {i : Time} (lost : b < i) (k : i+266*A.M.P.upper ≤ d)
    (sw : switch A.h x i) (missing : ¬member A x i)
    (before : ∀ y, b ≤ y → y < i → member A x y) : newContact f Y a t := by
  have id₀ : i ≤ d := le_self_add.trans k
  have vi := m.ordered.trans_lt lost
  have ai := l.le.trans vi.le
  have e := lost.le.trans id₀
  have old : ∀ y, v ≤ y → y < i → member A x y := by
    intro y h z
    rcases le_total y b with hy|hy
    · exact m.held _ ⟨h,hy⟩
    exact before _ hy z
  have test := r.tests _ x₀
  have gone := lost_life r.ground p.table vi sw missing old
    (test.check (.inl rfl) ai (id₀.trans T))
  have ages := m.lasts r.ground p life test l vi (id₀.trans T) (fun y h =>
    r.beforeLoss _ x₀ y ⟨l.le.trans h.1,h.2.le.trans (id₀.trans T)⟩ (old y h.1 h.2)
      i ⟨h.2,id₀.trans T⟩ missing) gone
  have arm := r.tracked p c cost life x₀ m l e T small ind vi id₀ (fun y h z =>
    ⟨r.ground,h,fun _ h₀ => old _ h₀.1 (h₀.2.trans_lt z),fun _ h₀ =>
      test.check (.inl rfl) (l.le.trans h₀.1) (h₀.2.trans (z.le.trans (id₀.trans T)))⟩)
  have donor := (r.paid p c cost x₀ m l e T small ind).during
    (m.before.le.trans vi.le) id₀ le_rfl
  obtain ⟨z,zd,re⟩ := arm.rejoin p positive c fast ages
    ((id₀.trans T).trans (cost.le.trans (add_le_add_left l.le _))) (test.narrow ai T)
    (fun y h z => r.youngAt _ x₀ y (ai.trans h) (z.trans T)) sw gone donor k
  exact ⟨x,x₀,j,u,v,i,z,l,vi,zd.trans T,m.before,m.short,arm,sw,gone,donor.until re.later.le zd,re⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
