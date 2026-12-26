module

public import Gacs.Paper.Lift21.Seed
public import Gacs.Paper.Amplifier.Long

/-! C ← 21.12. Iterate the short-range advance of 21.5. Avoid assuming a lifetime of 78 consecutive advances for a single cell. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (u : Orbit b) (w : Sample b) (n : ℕ) (x : ℤ)
abbrev big (f : Layout) (k : ℕ) : ℤ := B f.R (k+1)
def stint (f : Layout) (k : ℕ) : Time := (Twelve.span₀+3:Time) * (upper f.R (k+1):Time)
def inK (f : Layout) (k : ℕ) (l y : ℤ) := l ≤ y ∧ y ≤ l+big f k

/-- An actual upper body has appeared within 77 upper widths
of the two-body destination by the end of the second upper period. -/
def arrived := ∃ z t d,
  x-78*big b.plan n < z ∧ z < x+79*big b.plan n ∧
  (start b.plan n:Time) ≤ t ∧ t ≤ byFinish b.plan n ∧
    see (shown u) (n+1) w z t = some d

/-- The one-body contact claim still required of the local
extension dynamics in 21.5. Only the neighborhood used here
and dates with a full step remaining are quantified. -/
def oneBody :=
  ∀ y y' t, |y'-x| ≤ 79*big b.plan n → |y'-y| ≤ big b.plan n →
    (start b.plan n:Time) ≤ t → t+stint b.plan n ≤ start b.plan (n+1) →
    touches (shown u) w (n+1) y t →
    ∃ s, t ≤ s ∧ s ≤ t+stint b.plan n ∧ touches (shown u) w (n+1) y' s

/-- At most k admissible one-body advances carry a real contact
to any target tile intersecting the k-neighborhood of the source.
The successive contacts may occur at different dates. -/
theorem advance (h : oneBody u w n x) {z : ℤ} {r : Time} {d : Paint}
    (v : see (shown u) (n+1) w z r = some d)
    (l : (start b.plan n:Time) ≤ r) {k : ℕ} (small : k ≤ 78)
    (t : r + (k:Time)*stint b.plan n ≤ start b.plan (n+1))
    {y : ℤ} (near : |y-x|+(k:ℤ)*big b.plan n ≤ 79*big b.plan n)
    (dist : |z-y| < ((k:ℤ)+1)*big b.plan n) :
    ∃ s, r ≤ s ∧ s ≤ r+(k:Time)*stint b.plan n ∧
      touches (shown u) w (n+1) y s := by
  have p : 0 < big b.plan n := by exact_mod_cast (scales_pos b.plan.large (n+1)).1
  induction k generalizing y with
  | zero =>
    refine ⟨r,le_rfl,le_add_of_nonneg_right zero_le,z,d,?_,v⟩
    simpa only [Nat.cast_zero,zero_add,one_mul,big,across] using dist
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at near
    rw [Nat.cast_succ,add_mul,one_mul] at dist
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at t ⊢
    have a : 0 ≤ (k:ℤ)*big b.plan n := mul_nonneg (by positivity) p.le
    have q : 0 < ((k:ℤ)+1)*big b.plan n := by rw [add_mul,one_mul]; omega
    obtain ⟨y',o,g⟩ : ∃ y', |y'-y| ≤ big b.plan n ∧
        |z-y'| < ((k:ℤ)+1)*big b.plan n := by
      rw [abs_lt] at dist
      by_cases b₀ : |z-y| ≤ big b.plan n
      · exact ⟨z,b₀,by simpa using q⟩
      rw [abs_le] at b₀
      rcases le_total z y with e|e
      · exact ⟨y-big b.plan n,by rw [abs_le];omega,by rw [abs_lt];omega⟩
      · exact ⟨y+big b.plan n,by rw [abs_le];omega,by rw [abs_lt];omega⟩
    have n' : |y'-x|+(k:ℤ)*big b.plan n ≤ 79*big b.plan n := by
      have := abs_sub_le y' y x
      omega
    obtain ⟨s,e,m,live⟩ := ih (by omega) (le_trans le_self_add t) n' g
    have u' := (add_le_add_left m (stint b.plan n)).trans t
    obtain ⟨s',a',p',e'⟩ := h y' y s (by omega) (by rwa [abs_sub_comm]) (l.trans e) u' live
    exact ⟨s',e.trans a',p'.trans (add_le_add_left m _),e'⟩

/-- Seventy-eight one-body applications suffice for all subtiles of K.
The longer single application would exceed the printed 21.6 range. -/
theorem crossed (h : oneBody u w n x) (e : arrived u w n x)
    {y : ℤ} (l : inK b.plan n x y) :
    ∃ s, (start b.plan n:Time) ≤ s ∧ s ≤ start b.plan (n+1) ∧
      touches (shown u) w (n+1) y s := by
  obtain ⟨z,r,d,zl,zr,i,t,v⟩ := e
  have p : 0 < big b.plan n := by exact_mod_cast (scales_pos b.plan.large (n+1)).1
  have time : r + 78*stint b.plan n ≤ start b.plan (n+1) := by
    refine (add_le_add_left t _).trans_eq ?_
    rw [start_next]
    norm_num [byFinish,stint,C₂,Twelve.span₀]
    ring
  obtain ⟨s,a,k,m⟩ := advance u w n x h v i (k := 78) le_rfl
    (by simpa only [Nat.cast_ofNat] using time) (y := y)
    (by rw [abs_of_nonneg (sub_nonneg.mpr l.1)]; unfold inK at l; norm_num; omega)
    (by unfold inK at l; norm_num; rw [abs_lt]; omega)
  exact ⟨s,i.trans a,k.trans (by simpa only [Nat.cast_ofNat] using time),m⟩

end
end Gacs.Paper.Lift21
