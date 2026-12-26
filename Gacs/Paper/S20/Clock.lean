module

public import Gacs.Paper.S20.High
public import Gacs.Paper.S10.FullDwell

/-! Consumer F, the direct lower bound and wide upper bound for E.
G supplies the lower-period inequality for each completed pair
and the six-dwell margin for any remaining constant
part. A trace to a physical observation can end before the last stamp.
Both are about the same physical path. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)
    (c : Controls r) (M : Ten.Rob L.S L.D)

def watch (x y : ℤ) (a u v : Time) :=
  guarded r h x a false ∧ body y s.next.B ⊆ Ten.I s.next.B x false ∧
  Ten.active s.next.high a u ∧ Ten.active s.next.high a v ∧
  A.L.present (decoded r h y u)

/-- The width of the §16.4 trace-back hypothesis at y. The
surrounding growth arms reach one upper body in each direction. -/
def sweepBand (s : Level) (y z : ℤ) :=
  10*y-11*(s.next.B:ℤ) ≤ 10*z ∧ 10*z < 10*y+21*(s.next.B:ℤ)

/-- The §10.14 wide rectangle at x pays for the entire
§16.4 band of the site or its direct neighbor. -/
theorem sweep_inside {x y z : ℤ} (near : |y-x| ≤ (s.next.B:ℤ))
    (site : sweepBand s y z) : z ∈ Ten.I s.next.B x true := by
  rw [abs_le] at near
  rw [Ten.in_I]
  unfold sweepBand at site
  simp only [ite_true]
  omega

/-- The wide rectangle also pays for the §16.4 band of a visible neighbor that does not touch. -/
theorem sweep_visible {x y z : ℤ} (near : |y-x| ≤ 2*(s.next.B:ℤ))
    (site : sweepBand s y z) : z ∈ Ten.I s.next.B x true := by
  rw [abs_le] at near
  rw [Ten.in_I]
  unfold sweepBand at site
  simp only [ite_true]
  omega

/-- Ask for the delay path only on the interior of a disputed
long dwell. This pays all three lower dwells at either end
inside the same guard. No extension of a test rectangle. -/
def wideWatch (x y : ℤ) (a u v : Time) :=
  guarded r h x a true ∧ |y-x| ≤ (s.next.B:ℤ) ∧
  a+3*s.high ≤ u ∧ v+3*s.high ≤ a+3*s.next.high ∧
  A.L.present (decoded r h y u)

/-- At every paid time the entire arm band is clear of upper
damage. The lower damage still calls for island analysis. -/
theorem wideWatch.clear {x y z : ℤ} {a u v t : Time}
    (g : wideWatch r h x y a u v) (site : sweepBand s y z)
    (period : Ten.active s.next.high a t) :
    decoded r h z t ∉ A.L.bad :=
  fun e => g.1 _ period ⟨z,sweep_inside g.2.1 site,e⟩

/-- A direct proof by contradiction for a short pair need not produce
a detailed forward trace on pairs that already meet the deadline. -/
structure Clock (_c : Controls r) (M : Ten.Rob L.S L.D) : Prop where
  through : ∀ x a u v, guarded r h x a false → paired r h x a u v →
      M.P.lower = s.low → u+s.next.low ≤ v
  ongoing : ∀ x y a u v, wideWatch r h x y a u v → u ≤ v →
    (∀ t, u ≤ t → t ≤ v → decoded r h y t = decoded r h y u) →
      v+6*s.high < u+s.next.high

/-- A centered candidate pair cannot be shorter than the
charged lower period. No extension width is used here. -/
theorem minimum (p : M.P.lower = s.low) (k : Clock r h c M)
    (x : ℤ) (a : Time) (g : guarded r h x a false) :
    ¬Ten.short A.L (times s) (decoded r h) x a := by
  rintro ⟨u,v,pair,e⟩
  exact e.not_ge (k.through _ a u v g pair p)

/-- An interval still occupied by the same letter is shorter
than the upper period, using the wider computation guard. -/
theorem maximum (d : discrete h) (k : Clock r h c M)
    (x : ℤ) (a : Time) (g : guarded r h x a true)
    (y : ℤ) (b : |y-x| ≤ (s.next.B:ℤ)) :
    ¬Ten.long A.L (times s) (decoded r h) y a := by
  rintro ⟨u,v,centered,_,j,f,l,z⟩
  · have c₀ : ∀ t, u ≤ t → t ≤ v → decoded r h y t = decoded r h y u := by
      intro t a' b'
      by_contra ne
      obtain ⟨j₀,a₀,b₀,e₀⟩ := change_between (right_discrete (decoded_grid r h d)) a' ne
      exact z ⟨j₀,a₀,b₀.trans b',e₀⟩
    have margin : 6*s.high ≤ s.next.high := by
      refine le_trans ?_ (look_fits s)
      have q : 6 ≤ 2*s.Q := by have := (stages s).1; omega
      change 6 * (↑(upper s.plan.R s.n):Time) ≤ ↑(Nineteen.lookback s)
      unfold Nineteen.lookback
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) zero_le
    change u+s.next.high ≤ v at l
    change _ ∧ v ≤ a+3*s.next.high at j
    obtain ⟨t,endAt⟩ := exists_add_of_le
      (show 3*s.high ≤ v from (mul_le_mul_of_nonneg_right
        (by norm_num : (3:Time) ≤ 6) zero_le).trans (margin.trans (le_add_self.trans l)))
    have less : t ≤ v := by rw [endAt]; exact le_add_self
    have rent : u+3*s.high ≤ t := by
      apply le_of_add_le_add_left (a:=3*s.high)
      rw [← endAt,← add_assoc,add_comm (3*s.high) u,add_assoc,← add_mul]
      exact (add_le_add_right (show (3+3)*s.high ≤ s.next.high by norm_num;exact margin) _).trans l
    have start := c₀ _ (le_self_add (a:=u)) (rent.trans less)
    have front : a+3*s.high ≤ u+3*s.high := add_le_add_left centered _
    have back : t+3*s.high ≤ a+3*s.next.high := by
      rw [add_comm,← endAt];exact j.2
    have late := k.ongoing x y a (u+3*s.high) t ⟨g,b,front,back,start.symm ▸ f⟩ rent
      (fun z lo hi => (c₀ z (le_self_add.trans lo) (hi.trans less)).trans start.symm)
    rw [show (6:Time)*s.high = 3*s.high+3*s.high by ring,← add_assoc,
      add_comm t,← endAt,add_right_comm u] at late
    exact l.not_gt (lt_of_add_lt_add_right late)

/-- All the former off-center dwell tests still follow on a
history clear through their translated centered supports.
These include complete arm coverage for the long branch. -/
theorem full_periods (d : discrete h) (p : M.P.lower = s.low) (k : Clock r h c M)
    (x : ℤ) (a : Time) (g : Ten.dwellClear A.L s.next.B (times s) (decoded r h) x a)
    (y : ℤ) (b : body y s.next.B ⊆ Ten.I s.next.B x false) :
    ¬(Ten.priorShort A.L (times s) (decoded r h) y a ∨
      Ten.priorLong A.L (times s) (decoded r h) y a) :=
  Ten.prior_periods _ _ _ _ _ _ g (minimum r h c M p k) (maximum r h c M d k) b

end
end Gacs.Paper.Twenty
