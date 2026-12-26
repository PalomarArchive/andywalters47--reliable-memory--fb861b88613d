module

public import Cont.Rival
public import Cont.Retired3
public import Cont.Bare
public import Gacs.Paper.S19.FirstPacket

/-! **A new row is captured.** The base z was bare for one lookback up to the date m₀. Later its row is whole and low (ages well below
the end of the period, center in the low band) for the clearing time and one upper dwell. Then the decoder captures the row at a date
of this stretch: the first candidate after m₀ is an anchor, since no candidate lies in the lookback before it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m₀ q : ℕ} {t : Time}

/-- The row z is whole and low. -/
structure fresh (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop where
  row : whole j z a n
  young : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ageOf j (pt j z k) (date a n)+1 < j.s.U
  low : 4*ageOf j (pt j z ((j.s.Q/2:ℕ):ℤ)) (date a n) ≤ 3*j.s.Q

/-- Siblings away from the last age are on the same side of the cut. -/
theorem common_of {s : Level} {x y : Thirteen.Cell s} {dir : Bool} (h : siblings x y dir) (hx : x.age.val+1 < s.U)
    (hy : y.age.val+1 < s.U) : common x y := by
  rcases (link_facts x y dir h).1 with c|c
  · exact c
  · exfalso
    rcases c with ⟨_,c⟩|⟨_,c⟩ <;> unfold cutPair at c <;> omega

theorem fresh.members (f : fresh j z a n) : members j.r j.h z (date a n) ∧ lowRow j.r j.h z (date a n) := by
  have c := f.row.cohort
  refine ⟨⟨c.1,⟨c.1.1,fun i l => ?_⟩,c.2⟩,?_⟩
  · have l' : i+1 < j.s.Q := l
    refine common_of (c.1.1.2 i l) ?_ ?_
    · exact f.young i (by omega) (by omega)
    · exact f.young ((i+1:ℕ):ℤ) (by omega) (by omega)
  · exact f.low

/-- A date of the window as a time. -/
theorem fresh_at (lo : date a n ≤ t) (hi : t ≤ date a N) (all : ∀ m, n ≤ m → m ≤ N → fresh j z a m) :
    members j.r j.h z t ∧ lowRow j.r j.h z t := by
  obtain ⟨i,i1,i2,_,s⟩ := grid_of (j := j) lo hi
  have key : ∀ x, j.h x t = j.h x (date a i) := s
  have f := (all i i1 i2).members
  have row : stateRow j.r j.h z t = stateRow j.r j.h z (date a i) := funext fun k => congrArg j.r.state (key _)
  unfold Nineteen.members Nineteen.lowRow at f ⊢
  rw [row]
  exact ⟨⟨f.1.1,f.1.2.1,fun k l => by rw [key]; exact f.1.2.2 k l⟩,f.2⟩

/-- **The capture of a new row.** -/
theorem new_capture (bare₀ : ∀ i, i ≤ m₀ → bare j z (date a i)) (look : 2*j.s.Q*highN j.s ≤ m₀) (mq : m₀ ≤ q)
    (long : q+settleDwells j.s*highN j.s+highN j.s ≤ n) (near : date a n ≤ date a m₀+j.s.next.high) (nN : n ≤ N)
    (tests : ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N → guard j.A.M j.A.h (pt j z 0) v true)
    (sound : ∀ i, q ≤ i → i ≤ n → unhurt j.s j.L j.h z (date a i))
    (all : ∀ m, q ≤ m → m ≤ n → fresh j z a m) :
    ∃ c, date a m₀ ≤ c ∧ c ≤ date a n ∧ captures j.r j.h z c := by
  have Q0 : 0 < j.s.Q := by have := two_le j; omega
  obtain ⟨v,v1,v2,cand⟩ := whole_candidate (n₁ := q+settleDwells j.s*highN j.s) (n₂ := n) nN long tests
    (fun m x y => (all m (by omega) y).row) fun i x y => sound i (by omega) y
  have pat : patient j.r j.h z (date a v) := by
    intro t tv near'
    refine fresh_at (n := q) (N := v) ?_ tv fun m x y => all m x (by omega)
    have e : date a q+settleSpan j.s ≤ date a v := by
      have : settleSpan j.s = ((settleDwells j.s*highN j.s:ℕ):Time) := by
        unfold settleSpan
        push_cast
        rw [high_cast]
      rw [this,←date_add]
      exact date_le.mpr v1
    exact le_of_add_le_add_right (e.trans near')
  let P (i : ℕ) := date a m₀ ≤ (i:Time) ∧ candidate j.r j.h z i
  have here : P (a+v) := ⟨date_le.mpr (by omega),cand⟩
  have ex : ∃ i, P i := ⟨_,here⟩
  obtain ⟨since,first⟩ := Nat.find_spec ex
  have early : Nat.find ex ≤ a+v := Nat.find_min' ex here
  have least := fun i h => Nat.find_min' ex (m := i) h
  generalize Nat.find ex = w at since first early least
  have empty : vacantBefore j.r j.h z (w:Time) := by
    rintro ⟨u,uw,edge,old⟩
    obtain ⟨i,rfl⟩ := grid_candidate j.r j.h z j.gridline old
    rcases lt_or_ge (i:Time) (date a m₀) with left|right
    · have e1 : a+m₀ ≤ i+2*j.s.Q*highN j.s := by
        have h := since.trans edge
        unfold Nineteen.lookback date at h
        have h' : ((a+m₀:ℕ):Time) ≤ ((i+2*j.s.Q*highN j.s:ℕ):Time) := by
          push_cast
          push_cast at h
          exact h
        exact_mod_cast h'
      have e2 : i < a+m₀ := by unfold date at left; exact_mod_cast left
      have e3 : (i:Time) = date a (i-a) := by
        unfold date
        rw [show a+(i-a) = i by omega]
      rw [e3] at old
      have w := whole_of_cohort old.2.2
      exact bare₀ (i-a) (by omega) 0 (w 0 le_rfl (by have := two_le j; omega)).1
    · have := least i ⟨right,old⟩
      have uw' : i < w := by exact_mod_cast uw
      omega
  obtain ⟨c,c1,c2,cap,_⟩ := first_packet j.gridline first (.inl empty) (v := date a v) (by unfold date; exact_mod_cast early)
    ((date_le.mpr v2).trans (near.trans (add_le_add since le_rfl))) cand pat
  exact ⟨c,since.trans c1,c2.trans (date_le.mpr v2),cap⟩

end
end Gacs.Paper.SteadyBirth
