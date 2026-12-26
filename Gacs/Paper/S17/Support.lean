module

public import Gacs.Paper.S17.Brace

/-! 17.2 → Crossing.steady. Build the observed grant arm from a member entering after a missing interval, two side tests on a living parent and no terminal Finish. No survival after a child's loss is assumed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {i : ℕ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q : ℕ} {w : Purging A}

/-- The local history still needed after a real installation, throughout the
child's lifetime only. A parent which ceases to be a Member has no obligations
at that or any later date under these checks. -/
structure Support (A : Scene s S D) (x : ℤ) (j : Bool) (u v d : Time) : Prop where
  clean : ∀ b ∈ Set.Ico u d, member A (near A x j) b →
    ¬Gap15.terminal (A.F (A.h (near A x j) b))
  linked : ∀ b ∈ Set.Ico v d, member A (near A x j) b →
    braced (neighborsAt A (near A x j) b)
  child : ∀ b ∈ Set.Ico v d, ¬Gap15.terminal (A.F (A.h x b))

namespace Restored
variable (r : Restored A x j u v b) (g : Ground A) (p : Protocol f)
    (life : LifeRules A p.kill) (test : FrontTests A x a t)
    (placed : a < v) (disappears : v < d) (window : d ≤ t)
include r g p life test placed disappears window

/-- Both upper dwells needed for a mark pass before the first loss on
the funded clocks, provided there is no actual terminal cut on this life. -/
theorem lasts (clear : ∀ y ∈ Set.Ico v d, ¬Gap15.terminal (A.F (A.h x y)))
    (gone : ¬(A.F (A.h x d)).kind.live) : v+2*A.M.P.upper ≤ d := by
  have m : (atCell A ⟨x,v⟩).kind = .member := r.held _ ⟨le_rfl,r.ordered⟩
  have off := life.born _ _ r.born.1 (r.born.issued m p.heal).1 m
  have active : (A.F (A.h x v)).kind.live := by
    change (atCell A ⟨x,v⟩).kind.live
    rw [m]; trivial
  exact mature life.timed g disappears p.ratio
    (fun y h _ => arm_self A.M (test.check (Or.inl rfl)
      (placed.le.trans h.1.le) (h.2.trans window))) active off clear gone

/-- The verified grant, local protected readings and visible switch tests
supply the input for the physical repayment argument, even for simultaneous changes. -/
theorem arm (warm : Support A x j u v d)
    (young : ∀ y, v ≤ y → y < d → MemberRun A x v y) :
    JoinedArm f x j u v d := by
  have m : (atCell A ⟨x,v⟩).kind = .member := r.held _ ⟨le_rfl,r.ordered⟩
  have issued := (r.born.issued m p.heal).2.2.1
  have member₀ : member A (near A x j) u := by unfold member; rw [← f.actor]; exact issued.1
  have armed : (A.F (A.h (near A x j) u)).dying.self = false := by
    rw [←f.actor]; exact issued.2.2.2.2.2.2.1
  have right : ¬endCell (!j) (A.F (A.h (near A x j) u)).toHead := by
    rw [←f.actor]; exact fun e => issued.2.1 (Or.inl ⟨issued.1,e⟩)
  have monitored : ∀ y ∈ Set.Icc u d, guard A.M A.h (near A x j) y true := by
    intro y e
    have k : A.M.P.upper ≤ 3*A.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
    exact (test.test _ (Or.inr ⟨j,rfl⟩) _ ((placed.trans r.short).trans_le
      (add_le_add e.1 k)) (e.2.trans window)).2
  have main := parent_survives g p life r.before r.short disappears.le
    member₀ armed monitored (fun b₀ i m _ _ _ => warm.clean b₀ i m) (fun i h mem => warm.linked i h
      (mem _ ⟨r.before.le.trans h.1,le_rfl⟩))
  have access (b : Time) (h : v ≤ b) (l : b < d) :=
    warm.linked b ⟨h,l⟩ (main.live _ ⟨r.before.le.trans h,l.le⟩)
  refine ⟨r.born,r.started,r.before.le,main,young,?_,?_,fun b h l soon =>
    life.calm p.ratio r.born.1 (r.born.issued m p.heal).1 (young b h l) soon⟩
  · intro y h l
    rcases access y h l (!j) with e|e
    · exact raw_pair f e.1
    change index (A.F (A.h (near A x j) y)).toHead = _ at e
    rw [(main.until (r.before.le.trans h) l.le).fixed p.table] at e
    exact (right e).elim
  intro y h l
  rcases access y h l j with e|e
  · exact fun z => z.2.1 (raw_pair f e.1)
  intro z
  have k : endCell j (repairCells (readAt f (near A x j) y)).center.toHead := by
    change endCell j (f.repair (A.h (near A x j) y)).toActor.toHead
    rw [f.actor]; exact e
  have b₀ : (repairCells (readAt f (near A x j) y)).center.kind = .member := by
    change (f.repair (A.h (near A x j) y)).toActor.kind = .member
    rw [f.actor]; exact main.live _ ⟨r.before.le.trans h,l.le⟩
  exact z.2.2 (.inl ⟨b₀,k⟩)

end Restored

end
end Gacs.Paper.Seventeen
