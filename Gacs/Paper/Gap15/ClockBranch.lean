module

public import Gacs.Paper.Gap15.ClockSpend
public import Gacs.Paper.Gap15.ClockRank

/-! G §16.4 → §20.2. A clean March invocation spends the counter, advances, or points at its actual blocking sibling. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

/-- Include an age-zero cell if its blocker belongs to the same
period. It can then wait only at equal age towards the center. -/
theorem by_work {x y : Cell s} {b : Bool} (m : x.kind ≠ .germ)
    (z : x.age.val < s.U-1) (p : siblings x y b) (w : sameWork x y b)
    (stop : ¬siblings (plus x) y b) :
    y.age.val < x.age.val ∨ (x.age = y.age ∧ ahead y x) := by
  by_cases lo : 0 < x.age.val
  · exact (Gap15.TraceClock.obstructed m lo z p stop).2
  have off : ¬ common (plus x) y := by
    intro a
    exact stop ⟨p.1,p.2.1,Or.inl ⟨a,w.2⟩,p.2.2.2.1,fun g => (m g).elim⟩
  have plus := (plus_age z).1
  rcases w.1 with ⟨a,d⟩|⟨a,d⟩
  · exact False.elim (off (.inl ⟨a,by unfold Thirteen.layer at *;omega⟩))
  refine .inr ⟨Fin.ext ?_,a⟩
  by_contra ne
  exact off (.inr ⟨a,by unfold Thirteen.layer at *;omega⟩)

/-- The two observations needed by the time proof refer to
the same old cell. Neighbor age and address come from the
observed sibling relation itself. -/
theorem wait_link {dir : Bool}
    (m : (headAt r h j).kind ≠ .germ)
    (work : sameWork (headAt r h j) (headAt r h i) dir)
    (z : (headAt r h j).age.val < s.U-1)
    (w : i.x = j.x + sign dir*s.B)
    (p : siblings (headAt r h j) (headAt r h i) dir)
    (b : ¬siblings (plus (headAt r h j)) (headAt r h i) dir) (k : ℕ) :
    DelayLink r h i j k k := by
  have span : |i.x-j.x| = s.B := by
    rw [w,add_sub_cancel_left,abs_mul,show |sign dir| = 1 by cases dir <;> decide]
    simp
  refine ⟨span,?_⟩
  have addr := work.2.1
  have delay := by_work m z p work b
  have level : |(radius r h i:ℤ) - radius r h j| ≤ 1 := by
    unfold radius
    rw [Int.natCast_natAbs,Int.natCast_natAbs,addr]
    have q := abs_abs_sub_abs_le_abs_sub ((headAt r h j).addr.val + sign dir-center s)
      ((headAt r h j).addr.val-center s)
    rw [show (headAt r h j).addr.val+sign dir-center s-((headAt r h j).addr.val-center s) =
      sign dir by ring] at q
    have u₀ : |sign dir| = 1 := by cases dir <;> decide
    exact q.trans_eq u₀
  have rad (p : Event) : centerDist (headAt r h p) = radius r h p := by simp [centerDist,radius]
  rw [abs_le] at level
  rcases delay with y|⟨e,g⟩
  · have same := work.1
    obtain ⟨inside,age'⟩ := same.resolve_right (fun z₀ => y.not_ge z₀.2.1)
    unfold ahead at inside
    rw [rad,rad] at inside
    exact .inr ⟨by unfold age; unfold Thirteen.layer at age'; omega,by omega⟩
  unfold ahead at g
  rw [rad,rad] at g
  exact .inl ⟨by unfold age; rw [e],by omega⟩

/-- Include the zero counter case, and the case where the
inhibitory check at phase 65 leaves the phase unchanged. -/
theorem march_cases (p : Ten.Input (Cell s)) (w : Counter p₁)
    (cold : p.center.frozen.val = 0) (high : p.center.age.val < s.U-1) :
    let z := shoulderMarch p w
    (z.1.age = p.center.age ∧ marchLeft z.2 + 1 ≤ marchLeft w) ∨
    (z.1.age.val = p.center.age.val+1 ∧ marchLeft z.2 ≤ p₁) ∨
    (z.1.age = p.center.age ∧ marchLeft z.2 ≤ Seventeen.pause ∧
      ∃ b, p.adjacent b = true ∧ siblings p.center (p.side b) b ∧
        ¬siblings (plus p.center) (p.side b) b) := by
  by_cases stop : 0 < w.val ∧ w.val ≤ Seventeen.pause ∧ ¬mayMarch p
  · right; right
    have stays := (bypass p w stop.2.2).1
    refine ⟨congrArg (fun z => z.age) stays,?_,?_⟩
    · change marchLeft (resumed _ _) ≤ _
      rw [resumed,ite_eq_left stop]
      decide
    by_contra! none
    exact stop.2.2 ⟨cold,high,fun b a g => Or.inl (none b a g)⟩
  dsimp only [shoulderMarch]
  rw [resumed,ite_eq_right stop]
  by_cases one : w.val = 1
  · have good : mayMarch p := by_contradiction fun h => stop ⟨by omega,one.le.trans (by decide),h⟩
    right;left
    rw [march,(fires _).mpr one,ite_eq_left (And.intro rfl good),(plus_age high).1,
      reload ((fires _).mpr one)]
    exact ⟨rfl,by decide⟩
  left
  have no : ¬(waitStep true w).1 = true := mt (fires w).mp one
  rw [march,ite_eq_right (fun h => no h.1)]
  refine ⟨rfl,?_⟩
  by_cases zero : w.val = 0
  · simp [marchLeft,waitStep,zero,loaded,p₁,p₀]
  have back : w.val - 1 ≠ 0 := by omega
  simp only [marchLeft,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,zero,
    one,back,ite_false]
  omega

end
end Gacs.Paper.Frontier
