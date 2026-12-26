module

public import Gacs.Paper.Gap15.Release

/-! G, §15.16. Follow a surviving member backwards to every mandatory clearing of its accumulated healing count. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {u v r : Event} {a : Time} {o y : ℤ} {k : ℕ}

def armLength (s : Level) := (healSpan:ℤ)*s.B

/-- A physical load lies in the prescribed finite counter range.
Thus its anchor is within one healing arm to the left. -/
theorem anchor_bounds (p : Fields A) (x : Event) :
    anchor p x ≤ x.x ∧ x.x ≤ anchor p x+armLength s := by
  have e : loadAt p x ≤ healSpan := Nat.le_of_lt_succ
    (p.repair (A.h x.x x.t)).healing.isLt
  have m : (loadAt p x:ℤ)*s.B ≤ armLength s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity)
  unfold anchor
  exact ⟨sub_le_self _ (by positivity),by omega⟩

/-- A release crossing a given checkpoint on the causal
chain. Both the preceding and subsequent links are retained. -/
def payment (p : Fields A) (o : ℤ) (a : Time) (k : ℕ) (r v : Event) (y : ℤ) :=
  ∃ u q, Relation.ReflTransGen (older A o a k) r u ∧
    older A o a k u q ∧ Relation.ReflTransGen (older A o a k) q v ∧
    anchor p u ≤ y ∧ y < anchor p q ∧ y < u.x ∧ u.x ≤ y + armLength s ∧
    ∃ t ≤ q.t, u.x = q.x ∧ Release p u t

/-- Passing a checkpoint requires a discharge in the next
arm's length. There is no path-length or monotonicity premise. -/
theorem older.paid (d : Protocol p) (w : A.M.B = s.B) (ctl : p.controls)
    (trail : Relation.ReflTransGen (older A o a k) r v)
    (m : (atCell A r).kind = .member)
    (start : anchor p r ≤ y) (last : y < anchor p v) :
    payment p o a k r v y := by
  induction trail with
  | refl => exact False.elim (last.not_ge start)
  | @tail x z l e ih =>
    rcases le_or_gt (anchor p x) y with low|high
    · obtain ⟨t,q,f,r₀⟩ := older.release d w ctl e (older.member d.table w l m)
        (low.trans_lt last)
      have h := (anchor_bounds p z).1
      have u := (anchor_bounds p x).2
      exact ⟨x,z,l,e,.refl,low,last,by rw [f]; exact last.trans_le h,by omega,t,q,f,r₀⟩
    obtain ⟨u,q,v₀,e₀,c,h₀⟩ := ih high
    exact ⟨u,q,v₀,e₀,c.tail e,h₀⟩

namespace Boundary
variable {i : ℕ}

/-- Convert the recorded boundary activation into the first
link, so that the debit for that activation cannot be omitted. -/
theorem Border.link (z : b.Border 0 o k i r u) : older A o (b.time 0) k r u := by
  obtain ⟨t,j,h,g,sw,e,_,f,l⟩ := z.act
  exact ⟨z.donor,z.child,t,h,g,sw,e,Or.inr ⟨j,f,l⟩⟩

/-- All intruders have one causally contiguous member ancestry
from the fixed cut, with real block writes, not just aligned points. -/
theorem lineage (d : Protocol p) (h : b.Exit 0) (path : b.Moving) (w : b.Rival 0)
    {x : ℤ} (l : inside (b.strip 0) x) (z : belonging A (b.baseHere 0) x b.endTime) :
    ∃ r, r.x = b.site 0 ∧ b.time 0 ≤ r.t ∧ (atCell A r).kind = .member ∧
      Relation.ReflTransGen (older A (b.baseHere 0) (b.time 0) (stopAt s)) r ⟨x,b.endTime⟩ := by
  have e : (b.strip 0).l = b.site 0 := by simp [strip]
  have col := (inside_origin (A := A) (G := b.strip 0) (t := b.endTime)
    h.inner (h.start.trans e.ge)).1
  have mesh' : mesh s (b.strip 0) x :=
    ⟨l,fits_aligned A (G := b.strip 0) (p := ⟨x,b.endTime⟩) z.1⟩
  have live : (atCell A ⟨x,b.endTime⟩).kind.live := by rw [z.2]; trivial
  have old := b.dichotomy d.table h.test col le_rfl
    (d.table.budget.safeAge (Nat.le_add_right _ _)) (within_split h.limit) mesh' z.1 live
  rcases old with y|bad
  · have m : (atCell A ⟨x,b.endTime⟩).kind = .germ := y.1
    rw [z.2] at m; contradiction
  obtain ⟨i,h₀,r,q,s₀,x₀,k₀,_,chain⟩ := (leftOnly d h.test path w le_rfl bad).2
  have t₀ := (b.time_mono (Nat.le_succ_of_le h₀) (Nat.zero_le i)).trans s₀.span.1
  exact ⟨r,x₀.trans e,t₀,k₀,chain.head s₀.link⟩

end Boundary

end
end Gacs.Paper.Gap15
