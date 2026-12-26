module

public import Gacs.Paper.Frontier.CradleSkewGoal

/-! Use the Purge timer to recover a genuine adjacent pair, then bound all intervening advances on both writers. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

variable {p : Design} {δ : ℝ} {r : Stage p δ}

theorem Watched.track (k : Watched r x o a u) (start : a+r.s.high < v)
    (l : v ≤ t) (fin : t ≤ u) : Nonempty (Locus.Holding r.A x v t) := by
  exact k.col.lifetime (z':=⟨x,t⟩) l (fun q e =>
    (k.run q (start.trans_le e.1) (e.2.trans fin)).1.live)
    start fin (k.reads v ⟨le_self_add.trans start.le,l.trans fin⟩) k.room

theorem Watched.short (k : Watched r x o a u) (funds : funded r.s)
    (start : a+r.s.high < v) (l : v ≤ t) (fin : t ≤ u)
    (span : t ≤ v+266*r.s.high) :
    posAge r x v ≤ posAge r x t ∧ posAge r x t ≤ posAge r x v+4 := by
  obtain ⟨h⟩ := k.track start l fin
  have m := meter r funds h (k.run t (start.trans_le l) fin).1.former
  exact ⟨m.1,m.2.2 span⟩

theorem Watched.forward (k : Watched r (pitch r o i) o a u)
    (funds : funded r.s) (room : i+1 < r.s.Q) (start : a+r.s.high < v)
    (eq : v+266*r.s.high = t) (fin : t ≤ u) :
    ∃ w ∈ Set.Icc v t, siblings (atCell r.A ⟨pitch r o i,w⟩)
      (atCell r.A ⟨pitch r o (i+1),w⟩) true := by
  let y := pitch r o i
  have good : IntervalChecks r.A.M r.A.h y v t := by
    refine ⟨r.ground.tests,r.ground.regular.right,r.ground.regular.finite,
      fun w l h => (r.ground.letters _ (k.run w (start.trans_le l) (h.trans fin)).1.live).1,
      fun w l h => ?_⟩
    exact (k.reads w ⟨le_self_add.trans (start.le.trans l),h.trans fin⟩ w le_rfl
      (lt_add_of_pos_right _ (r.M.P.pos.trans_le r.M.P.ordered))).2
  obtain ⟨w,l,h,off⟩ := (actualPurge r).interrupt good eq.le
  obtain ⟨old,base,_⟩ := k.run w (start.trans_le l) (h.trans fin)
  have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
  have idx : index (atCell r.A ⟨y,w⟩).toHead = i := by
    apply mul_right_cancel₀ pos.ne'
    change o + (i:ℤ)*r.s.B - index (atCell r.A ⟨y,w⟩).toHead*r.s.B = o at base
    omega
  have int : ¬endCell true (atCell r.A ⟨y,w⟩).toHead := by
    unfold endCell endAddr
    rw [idx,ite_eq_left rfl]
    change (i:ℤ) ≠ (r.s.Q:ℤ)-1
    omega
  have pair : supportsAt (neighborsAt r.A y w) true := by
    by_contra missing
    exact off ⟨true,⟨old.live,missing,old.unprotected funds le_rfl int⟩,
      Or.inr (.inl old.former)⟩
  have dest : Gap15.near r.A y true = pitch r o (i+1) := by
    change o + (i:ℤ)*r.s.B + (r.s.B:ℤ) = o + ((i+1:ℕ):ℤ)*r.s.B
    push_cast
    ring
  refine ⟨w,⟨l,h⟩,?_⟩
  rw [←dest]
  exact (contact pair).1

end
end Gacs.Paper.Frontier.Cradle.Splice

