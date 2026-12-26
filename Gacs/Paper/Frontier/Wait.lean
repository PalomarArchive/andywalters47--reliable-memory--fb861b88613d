module

public import Gacs.Paper.Frontier.Fast
public import Gacs.Paper.Gap15.ClockRank

/-! G → F. Translate a forward-ordered §16.4 wait trace into the exact Reason and Route used by the ongoing epoch test. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}
variable {i j : Event} {k m l : ℕ}

/-- A failed sibling test in March, before either endpoint
reaches the work-period cut. The earlier end gives the actual
blocking neighbor. -/
def blocks (r : Reader s L U) (h : History ℤ L.S) (i j : Event) :=
  let x := headAt r h j
  let y := headAt r h i
  x.kind ≠ .germ ∧ 0 < x.age.val ∧ x.age.val < s.U-1 ∧
    ∃ d, i.x = j.x + sign d*s.B ∧ siblings x y d ∧ ¬siblings (plus x) y d

/-- The two delay directions in §16.4 are forced by the
failed local test. Both yield the actual §20 reason with
zero exceptional debit. -/
theorem blocker (d : blocks r h i j) (k : ℕ) :
    Reason r h i j k k Seventeen.linkPrice 0 := by
  obtain ⟨m,a,z,u,w,p,b⟩ := d
  have span : |i.x-j.x| = s.B := by
    rw [w,add_sub_cancel_left,abs_mul,show |sign u| = 1 by cases u <;> decide]
    simp
  obtain ⟨addr,delay⟩ := Gap15.TraceClock.obstructed m a z p b
  have level : |(radius r h i:ℤ) - radius r h j| ≤ 1 := by
    unfold radius
    rw [Int.natCast_natAbs,Int.natCast_natAbs,addr]
    have q := abs_abs_sub_abs_le_abs_sub ((headAt r h j).addr.val + sign u-center s)
      ((headAt r h j).addr.val-center s)
    rw [show (headAt r h j).addr.val+sign u-center s-((headAt r h j).addr.val-center s)
      = sign u by ring] at q
    have u₀ : |sign u| = 1 := by cases u <;> decide
    exact q.trans_eq u₀
  have rad (p : Event) : centerDist (headAt r h p) = radius r h p := by
    simp [centerDist,radius]
  rw [abs_le] at level
  rcases delay with y|⟨e,g⟩
  · have same : common (headAt r h j) (headAt r h i) := by
      rcases p.2.2.1 with ok|cut
      · exact ok.1
      rcases cut.2 with ⟨_,f,l⟩|⟨_,f,l⟩ <;> omega
    obtain ⟨inside,age'⟩ := same.resolve_right (fun z₀ => y.not_ge z₀.2.1)
    unfold ahead at inside
    rw [rad,rad] at inside
    exact .outer span (by unfold age; unfold Thirteen.layer at age'; omega) (by omega)
  unfold ahead at g
  rw [rad,rad] at g
  exact .inner span (by unfold age; rw [e]) (by omega)

/-- An alternate trace in §16.4, in forward order. A rough
interval pays a separate cap on elapsed time and on reverse
clock and address losses. The statement permits any number
of such intervals. -/
inductive Delay (r : Reader s L U) (h : History ℤ L.S) (u : Time) :
    Event → ℕ → ℕ → Prop
  | start (i : Event) (k n : ℕ) (b : i.t ≤ u+n*s.high) : Delay r h u i k n
  | wait {i j : Event} {k w : ℕ} (old : Delay r h u i k w)
      (msg : blocks r h i j) (later : i.t ≤ j.t)
      (lag : j.t ≤ i.t+(Seventeen.linkPrice:Time)*s.high) : Delay r h u j k w
  | tick {i j : Event} {k l w : ℕ} (old : Delay r h u i k w)
      (same : i.x = j.x) (addr : (headAt r h i).addr = (headAt r h j).addr)
      (later : i.t ≤ j.t) (lag : j.t ≤ i.t+(p₁:Time)*s.high)
      (age : Twenty.age r h i k+1 = Twenty.age r h j l) : Delay r h u j l w
  | rough {i j : Event} {k l w : ℕ} (old : Delay r h u i k w)
      (n a d : ℕ) (later : i.t ≤ j.t) (lag : j.t ≤ i.t+n*s.high)
      (loss : age r h i k ≤ age r h j l+a) (dist : radius r h i ≤ radius r h j+d) :
      Delay r h u j l (w+(n+p₁*a+Seventeen.linkPrice*d))

/-- The time bound uses precisely the same events and
winding numbers and never spends more than the given cap. -/
theorem Delay.route (d : Delay r h u i k m) :
    ∃ z ≤ m, Twenty.Route r h u i k z := by
  induction d with
  | start i k n b => exact ⟨n,le_rfl,.base i k n b⟩
  | wait _ msg t e ih =>
    obtain ⟨z,l,p⟩ := ih
    exact ⟨z+0,by omega,.step p (blocker msg _) t e⟩
  | tick _ site addr t e step ih =>
    obtain ⟨z,l,p⟩ := ih
    exact ⟨z+0,by omega,.step p (.march site step (by unfold radius; rw [addr])) t e⟩
  | rough _ n a d t e loss dist ih =>
    obtain ⟨z,l,p⟩ := ih
    refine ⟨_,?_,.step p (.exception n) t e⟩
    exact Nat.add_le_add l (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega)) _) (Nat.mul_le_mul_left _ (by omega)))

end
end Gacs.Paper.Frontier
