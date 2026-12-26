module

public import Gacs.Paper.S17.PurgeService
public import Gacs.Paper.S13.Propagation

/-! Purge in Lemma 17.2(1) before §20.2. A detached old
site has an interior sibling somewhere in the preceding
window on any requested nonterminal side. This does not
assume that any one exposed position stays exposed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u : Time} {f : Gap15.Fields A} {n : ℕ} {j : Bool}

namespace Scan
variable (b : Scan f I a T)
include b

/-- Neither an active growth end nor a protected outward
germ can occupy a nonterminal side of a letter already
near Finish. Member protection also requires a true end. -/
theorem unprotected {z : Cell s} (h : durable z n) (k : n ≤ 40000)
    (p : ¬endCell j z.toHead) : ¬protectedNow z j := by
  have late : z.kind ≠ .member → s.stop < z.age.val := by
    intro e
    have old := h.resolve_left e
    have cap := (b.reserve k).2
    omega
  rintro (r|⟨ext,g⟩|⟨_,_,d⟩|⟨m,_,r⟩)
  · exact p r.2
  · have z₀ := late (by rintro y; rw [y] at ext; rcases ext with e|e <;> contradiction)
    have w := stages s
    have w' := Gap15.stop_le s
    rcases g with ⟨_,e⟩|⟨_,e⟩ <;> omega
  · exact p d
  exact r.elim (fun k₀ => (late (by rw [m]; decide)).asymm (k₀.trans_le (Gap15.stop_le s)))
    (fun v => p (germ_end v))

/-- The consequence of 14.3 on an actual detached letter,
allowing 266 whole upper periods and all intervening
physical speedups. A neighbor must have passed the local
sibling check at least once during that time. -/
theorem support_read (w : Purging A) (g : Detached A I a ⟨x,t⟩)
    (y : durable (atCell A ⟨x,t⟩) n) (m : n+1596 ≤ 40000)
    (h : a+46*A.M.P.upper ≤ u) (q : u+266*A.M.P.upper = t) (d : t ≤ T)
    (p : ¬endCell j (atCell A ⟨x,t⟩).toHead) :
    ∃ i, u ≤ i ∧ i ≤ t ∧ Detached A I a ⟨x,i⟩ ∧
      durable (atCell A ⟨x,i⟩) (n+1596) ∧
      index (atCell A ⟨x,i⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
      supportsAt (neighborsAt A x i) j := by
  have all := fun i (l : u ≤ i) (e : i ≤ t) => b.rollback (h.trans l) e d g y m
    (q.ge.trans (add_le_add_left l _))
  have run : IntervalChecks A.M A.h x u t :=
    ⟨b.ground.tests,b.ground.regular.right,b.ground.regular.finite,
      fun i l e => (b.ground.letters _ (all i l e).1.live).1,
      fun i l e => (b.survey _ g.here i (le_self_add.trans (h.trans l)) (e.trans d)).2⟩
  obtain ⟨i,l,e,c⟩ := w.interrupt run q.le
  obtain ⟨s₀,k,r⟩ := all i l e
  refine ⟨i,l,e,s₀,r,k,?_⟩
  by_contra miss
  have notEnd : ¬endCell j (atCell A ⟨x,i⟩).toHead := by
    unfold endCell
    rw [k]
    exact p
  have d₀ := b.shallow b.strict.watch s₀
    (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      (h.trans l)) (e.trans d) (!j)
  exact c ⟨j,⟨s₀.live,miss,b.unprotected r m notEnd⟩,Or.inl d₀⟩
end Scan

end
end Gacs.Paper.Seventeen
