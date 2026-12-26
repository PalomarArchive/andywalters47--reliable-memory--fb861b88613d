module

public import Gacs.Paper.S17.WeakStart
public import Gacs.Paper.S17.Inward
public import Gacs.Paper.Gap15.Recent

/-! G → 15.17 → 16.1. A member at an unjoined interior edge must have seen a real change within the service budget. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus

open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
    {a b t u v : Time} {x y z o : ℤ} {j : Bool}

/-- The actual two-site state before any inference about strong edges. -/
def freeFace (A : Scene s S D) (x : ℤ) (j : Bool) (t : Time) :=
  member A x t ∧ ¬endCell j (A.F (A.h x t)).toHead ∧
    ¬siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j

theorem WeakStart.free (e : WeakStart A o x t j) : freeFace A x j t :=
  ⟨e.member.2,e.loose,mt joined_iff.mpr e.openFace⟩

/-- The physical service account applies on any unbroken free
face, in either direction, including non-unit spacing. -/
theorem freeChecks (g : Ground A) (w : p.writes) (h : A.M.P.upper = s.high)
    (k : ∀ v ∈ Set.Icc a t, guard A.M A.h x v true)
    (f : ∀ v ∈ Set.Icc a t, freeFace A x j v) : p.Open x a t := by
  have m (v) (d : v ∈ Set.Icc a t) : (p.repair (A.h x v)).kind = .member := by
    rw [p.actor]
    exact (f v d).1
  refine ⟨g.regular.right,g.regular.finite,h,g.tests,w,?_,k,m,?_⟩
  · intro v d
    have l : (A.F (A.h x v)).kind.live := by
      rw [show (A.F _).kind = .member from (f v d).1]
      simp [Kind.live]
    exact ⟨(g.letters _ l).1,by simp [m v d,Kind.live]⟩
  intro v d
  obtain ⟨m',e,b⟩ := f v ⟨d.1.le,d.2.le⟩
  exact by_contradiction fun n => b (heardSibling (f:=p) m' e n)

/-- Include both incomplete dwells. There is no supplied list of
switches and no assumption on which timers were already running. -/
theorem freeBound (r : p.Open x a t) :
    t ≤ a+((outCost+returnCost:ℕ):Time)*s.high := by
  have c : s.high ≤ ((outCost+returnCost:ℕ):Time)*s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ outCost+returnCost by decide))
  rcases le_or_gt t (a+s.high) with short|long
  · exact short.trans (add_le_add_right c _)
  obtain ⟨i,vi,l,_,m,_,_⟩ := r.recent le_rfl long.le
  obtain ⟨k,_,vk,u,n,_,last⟩ := r.recent long.le le_rfl
  have h : s.high ≤ 3*s.high := le_mul_of_one_le_left zero_le (by norm_num)
  obtain ⟨tip,_,_,stay,_⟩ := (r.trim (c:=i) (d:=k) vi vk).history (last i (l.trans long.le) m) m n
    (le_self_add.trans long.le) (l.trans (add_le_add_right h _))
    (u.trans (add_le_add_right h _)) 0 0 (Nat.zero_le _)
  have q : retreatCost tip ≤ outCost+returnCost := by
    unfold retreatCost
    split <;> omega
  exact stay.retreat.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast q) zero_le) _)

/-- A clear approach extending back by the inference allowance
forces at least one intervening join, nonmember, or protected end. -/
theorem CoveredStart.interrupted (e : CoveredStart A o x t j)
    (g : Ground A) (w : p.writes) (h : A.M.P.upper = s.high) :
    ∃ v ∈ Set.Icc (t-splitDuration s) t, ¬freeFace A x j v := by
  by_contra! all
  have vx : x ∈ Set.Icc (x-collar s) (x+collar s) := by
    have i : 0 ≤ collar s := by unfold collar; positivity
    exact ⟨sub_le_self _ i,le_add_of_nonneg_right i⟩
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  have r : p.Open x (t-splitDuration s) t :=
    freeChecks g w h (fun v d => e.around.guard vx (d.1.trans_lt (lt_add_of_pos_right _ pos))
      (d.2.trans le_self_add)) all
  have less : ((outCost+returnCost:ℕ):Time)*s.high < splitDuration s :=
    mul_lt_mul_of_pos_right
      (by exact_mod_cast (show outCost + returnCost < splitCharge by decide)) (h ▸ pos)
  have room : splitDuration s ≤ t := le_add_self.trans e.past
  exact (freeBound r).not_gt ((add_lt_add_right less _).trans_eq (tsub_add_cancel_of_le room))

end
end Gacs.Paper.Seventeen.Locus
