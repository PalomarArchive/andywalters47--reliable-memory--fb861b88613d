module

public import Gacs.Paper.Gap15.ClockPriorRun

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.FirstBlock
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 700000
variable {p : Design} {e : ℝ} (j : Stage p e) (o : ℤ) (a base : Time)
def dueAt (F : Finset ℤ) := base + F.card * (1024*j.s.high)
-- Test the stored price at the actual observation, not a future cell.
def room (x : ℤ) (v : Time) (F : Finset ℤ) :=
  let i : Event := ⟨x,v⟩
  v + (splitReserve j.s (age j.r j.h i 0) (radius j.r j.h i) 0:Time)*j.s.high +
    512*j.s.high ≤ dueAt j base F
inductive ListAt : Time → Finset ℤ → Prop
  | nil : ListAt a ∅
  | next {w v F x} : ListAt w F → w ≤ v → x ∉ F → resident j.r j.h o ⟨x,v⟩ →
      room j base x v (insert x F) → ListAt v (insert x F)
variable {j o a base} {F : Finset ℤ} {t w u v : Time} {x y : ℤ} {m : ℕ}
abbrev Entry (j : Stage p e) (o : ℤ) (a base : Time) (y : ℤ) (u : Time) :=
  ∃ r S, r ≤ u ∧ ListAt j o a base r S ∧ room j base y r S
theorem registered (h : ListAt j o a base t F) (on : y ∈ F) : Entry j o a base y t := by
  induction h with
  | nil => simp at on
  | @next w v G x prev order fresh res cost ih =>
    rcases Finset.mem_insert.mp on with rfl|old
    · exact ⟨v,_,le_rfl,.next prev order fresh res cost,cost⟩
    obtain ⟨r,S,rs,lr,price⟩ := ih old
    exact ⟨r,S,rs.trans order,lr,price⟩
-- A blocker of a paid clock either has its own earlier discount or acquires one here.
theorem actual_block (h : ListAt j o a base t F) (tw : t ≤ w)
    (price : splitBalance j.r j.h (dueAt j base F) ⟨x,w⟩ m)
    (start : w ≤ u) (lag : u ≤ w+j.s.high)
    (link : DelayLink j.r j.h ⟨y,u⟩ ⟨x,w⟩ 0 0)
    (res : resident j.r j.h o ⟨y,u⟩) :
    Entry j o a base y u := by
  by_cases seen : y ∈ F
  · obtain ⟨r,S,rs,lr,q⟩ := registered h seen
    exact ⟨r,S,rs.trans (tw.trans start),lr,q⟩
  have cost : room j base y u (insert y F) := by
    have n : splitReserve j.s (age j.r j.h ⟨y,u⟩ 0) (radius j.r j.h ⟨y,u⟩) 0 ≤
        splitReserve j.s (age j.r j.h ⟨x,w⟩ 0) (radius j.r j.h ⟨x,w⟩)
          (cutCalls (headAt j.r j.h ⟨x,w⟩) m) + 201 := by
      unfold splitReserve
      rcases link.2 with ⟨e,d⟩|⟨e,d⟩ <;> omega
    have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr n) (zero_le : (0:Time) ≤ j.s.high)
    simp only [room,dueAt,Finset.card_insert_of_notMem seen,Nat.cast_add,Nat.cast_one]
    simp only [splitBalance,dueAt] at price
    rify at lag price more ⊢
    linarith only [lag,price,more,show (0:ℝ) ≤ j.s.high by positivity]
  exact ⟨u,_,le_rfl,.next h (tw.trans start) seen res cost,cost⟩
end
end Gacs.Paper.Frontier.Stage.FirstBlock
