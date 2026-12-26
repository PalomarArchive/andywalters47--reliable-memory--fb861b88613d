module

public import Gacs.Paper.S17.FenceRoll

/-! §17.2. Purge on one unbroken alien lifetime forces a distinct earlier alien only one physical body away. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- A surviving wrong column over 266 upper periods had a
protecting peer at a real observation date in the same suffix.
That peer must still lie inside the opening, since exterior
activation and old stock were excluded separately. -/
theorem advance (guard : pass A I o K a c b) (kill : Purging A) (loc : x ∈ I)
    (enough : c+46*A.M.P.upper ≤ u) (eq : u+266*A.M.P.upper = t)
    (end' : t ≤ b) (bad : stray A o x t)
    (old : durable (atCell A ⟨x,t⟩) m) (cap : m+402 ≤ 40000)
    (ne : ¬endCell j (atCell A ⟨x,t⟩).toHead) :
    near A x j ∈ I ∧ ∃ v ∈ Set.Icc u t, stray A o (near A x j) v ∧
      durable (atCell A ⟨near A x j,v⟩) (m+402) ∧
      Locus.residue A (near A x j) v = Locus.residue A x t + sign j := by
  have back (i) (l : u ≤ i) (h : i ≤ t) := w.rollback guard loc (enough.trans l)
    h end' (eq.ge.trans (add_le_add_left l _)) bad old (by omega)
  have before : a+A.M.P.upper ≤ u := w.warm.le.trans (le_self_add.trans enough)
  have run : IntervalChecks A.M A.h x u t :=
    ⟨w.ground.tests,w.ground.regular.right,w.ground.regular.finite,
      fun i l e => (w.ground.letters _ (back i l e).1.1).1,
      fun i l e => (w.survey _ loc i (le_self_add.trans (before.trans l)) (e.trans end')).2⟩
  obtain ⟨i,l,h,off⟩ := kill.interrupt run eq.le
  obtain ⟨str,delta',prior⟩ := back i l h
  have date := enough.trans l
  have edge : ¬endCell j (atCell A ⟨x,i⟩).toHead := by
    unfold endCell
    unfold Locus.residue at delta'
    rw [delta']
    exact ne
  have grant : supportsAt (neighborsAt A x i) j := by
    by_contra miss
    apply off
    refine ⟨j,⟨str.1,miss,w.toScan.unprotected prior (by omega) edge⟩,?_⟩
    by_cases m : (atCell A ⟨x,i⟩).kind = .member
    · exact Or.inl (w.capped guard loc (le_trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) date)
        (h.trans end') str m (!j))
    exact Or.inr (Or.inl m)
  obtain ⟨kin,cross⟩ := Locus.contact grant
  have start := before.trans l
  have first := w.toScan.head_ok (w.surveyed loc start (h.trans end'))
    (le_add_self.trans start) str.1
  have nxt := str.pair w.width kin edge
  have seen := w.observe_next loc j ⟨le_self_add.trans date,h.trans end'⟩
  have last := w.toScan.head_ok seen (le_add_self.trans start) nxt.1
  obtain ⟨move,due⟩ := ancient_peer first last prior edge kin cross
  have inside : near A x j ∈ I := by
    by_contra outside
    exact w.outside guard (neighbor_charged f w.room' loc j i) outside
      (le_self_add.trans date) (h.trans end') nxt (due.more cap)
  exact ⟨inside,i,⟨l,h⟩,nxt,due,move.trans (congrArg (· + sign j) delta')⟩
end Fence

end
end Gacs.Paper.Seventeen
