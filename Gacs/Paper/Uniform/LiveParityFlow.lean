module

public import Gacs.Paper.Uniform.LiveParityDates

/-! §19.1 → §19.5. Composing each physical recheck as a single copy on the information pins. The eyes used for actual evaluation calls see the unaltered clock. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

def view (v : Visit) (X : ℕ → Thread) (t : ℕ) := X (project v t)

def ordinaryDays (v : Visit) (X : ℕ → Thread) :=
  ∀ t, v.s.compute ≤ Wave.count v.s v.addr t → t < 132*v.s.process →
    ordinary (v.compute (clock v.s (Wave.count v.s v.addr t))) →
    runs (perform v (clock v.s (Wave.count v.s v.addr t))) (X t) (X (t+1))

def checked (v : Visit) (X : ℕ → Thread) :=
  ∀ h : Index, runs (Systematic.transfer 36 (38+2*h.2.val))
    (X (day v (first v h))) (X (day v (last v h)))

variable {X : ℕ → Thread}

/-- Stuttering on a completed copy is an identity even if
all the unwatched bits change between the two endpoints. -/
theorem loop {l r : Thread} (d : runs (Systematic.transfer 36 k) l r) :
    runs (Systematic.transfer 36 k) r r := by
  have y : r 36 = l 36 := by simpa [Systematic.transfer] using d 36 (by unfold Systematic.needed Systematic.watch; omega)
  intro i h
  rw [Systematic.transfer,y]
  by_cases a : i=k
  · simpa [Systematic.transfer,a] using d i h
  simp only [a,ite_false]

theorem viewed (paid : calendarFee v.setup ≤ v.s.plan.R)
    (a : ordinaryDays v X) (b : checked v X) : Follows v (view v X) := by
  intro t lo hi
  change runs _ (view v X t) (view v X (t+1))
  by_cases e : ∃ h, has v h (Wave.count v.s v.addr t)
  · obtain ⟨h,r⟩ := e
    obtain ⟨l,u⟩ := entered h r
    have step : perform v (clock v.s (Wave.count v.s v.addr t)) =
        Systematic.transfer 36 (38+2*h.2.val) := by
      obtain ⟨k,tick⟩ := Nat.exists_eq_add_of_le r.1
      have z := r.2
      rw [last,tick] at z
      rw [tick]
      exact (scheduled paid h (by omega : k < v.code)).2
    rw [step,view,view,passage (t:=t+1) h (by omega) (by omega)]
    rcases l.eq_or_lt with p|p
    · rw [← p,left]; exact b h
    rw [passage h p u.le]
    exact loop (b h)
  have miss := not_exists.mp e
  rw [view,view,(exterior miss).1,(exterior miss).2]
  exact a t lo hi (other _ miss)

theorem flow (paid : calendarFee v.setup ≤ v.s.plan.R) (addr : Wave.inside v.s v.addr)
    (a : ordinaryDays v X) (b : checked v X)
    (stable : ∀ t, day v v.s.compute ≤ t → t < 132*v.s.process →
      Systematic.pins (shifted v X v.s.compute) (X t)) :
    Systematic.Flow v (view v X) := by
  refine ⟨viewed paid a b,addr,paid,?_⟩
  intro t lo hi
  rw [Systematic.shifted,view,origin,view]
  apply stable _ (lo.trans limits.1)
  exact lt_of_le_of_lt limits.2 (max_lt hi (cutoff paid addr))


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

