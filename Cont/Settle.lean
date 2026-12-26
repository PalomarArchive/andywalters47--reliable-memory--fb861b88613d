module

public import Cont.Close

/-! A shown complete row is really complete one upper dwell later, and an empty row stays empty. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n m : ℕ}

def full (l : Life Q G L H M D N) (n : ℕ) : Prop := ∀ i, 0 ≤ i → i < Q-1 → l.link n i

theorem full_next (s : 2*H ≤ n) (k : n < N) (nc : ∀ b, ¬l.ret b (n+1)) (h : l.full n) : l.full (n+1) := by
  have alive (i : ℤ) (a : 0 ≤ i) (b : i < Q) : ¬l.died (n+1) i := fun d => by
    rcases died_open d (fun ⟨b,c⟩ => nc b c.2.1) with ⟨x,y⟩|⟨x,y⟩
    · exact y (h i a x)
    · exact y (h (i-1) (by omega) (by omega))
  exact fun i a b => link_next s k (h i a b) (alive i a (by omega)) (alive (i+1) (by omega) (by omega))

/-- A complete row stays complete until a special site is retired. -/
theorem full_on (s : 2*H ≤ n) (h : l.full n) (nm : n ≤ m) (mN : m ≤ N) (nc : ∀ b v, n < v → v ≤ m → ¬l.ret b v) : l.full m := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m a ih => exact full_next (by omega) (by omega) (fun b => nc b _ (by omega) le_rfl) (ih (by omega) fun b v x y => nc b v x (by omega))

theorem empty_next (s : 2*H ≤ n) (k : n < N) (h : ∀ i, ¬l.here n i) (i : ℤ) : ¬l.here (n+1) i := by
  rw [here_next s k]
  rintro (⟨a,_⟩|⟨w,b⟩)
  · exact h i a
  have po := l.pos; have wi := l.wide; have iw := (l.inside b.1).2; have lb := l.long b.1
  rcases born_side b with q|q
  · exact h _ (.inl (donor_right q (n := n) (by omega) (by omega) (by omega)).1)
  · exact h _ (.inl (donor_left q (n := n) (by omega) (by omega) (by omega)).1)

theorem empty_on (s : 2*H ≤ n) (h : ∀ i, ¬l.here n i) (nm : n ≤ m) (mN : m ≤ N) : ∀ i, ¬l.here m i := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m a ih => exact empty_next (by omega) (by omega) (ih (by omega))

/-- A row which is shown complete for one upper dwell is really complete. -/
theorem full_touch (s : 3*H ≤ m) (mN : m ≤ N) (h : ∀ r, m ≤ r+H → r ≤ m → l.full r) (i : ℤ) (a : 0 ≤ i) (b : i < Q-1) :
    l.touch m i := by
  have po := l.pos; have wi := l.wide
  have o := on_here (l := l) (i := i) (n := m) (by omega) (link_here mN (h m (by omega) le_rfl i a b)).1
    fun r x y => (link_here (by omega) (h r x y i a b)).1
  have o' := on_here (l := l) (i := i+1) (n := m) (by omega) (link_here mN (h m (by omega) le_rfl i a b)).2
    fun r x y => (link_here (by omega) (h r x y i a b)).2
  exact (link_real o o' (h m (by omega) le_rfl i a b)).1

/-- **With few odd events the row is complete or empty at some date of a long stretch.** -/
theorem decided (q0 : 0 ≤ Q) {S K : ℕ} (s : 4*H ≤ S) (nN : S+K ≤ N)
    (late : (135*Q.toNat+181+360*l.oddsum S K)*(221*(M+4*H+2+(D+4*H+2))) < K) :
    ∃ n, S ≤ n ∧ n ≤ S+K ∧ (l.full n ∨ ∀ i, ¬l.here n i) := by
  by_cases tn : ∀ k < K, l.Torn (S+k)
  · exact ⟨S+K,by omega,le_rfl,l.broken q0 s nN tn (.inl late)⟩
  · push Not at tn
    obtain ⟨k,kK,h⟩ := tn
    exact ⟨S+k,by omega,by omega,.inl (by unfold Torn at h; push Not at h; exact h)⟩

end
end Gacs.Paper.SteadyBirth.Erosion.Life
