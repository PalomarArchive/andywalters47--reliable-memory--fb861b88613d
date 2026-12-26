module

public import Gacs.Paper.Uniform.LivePassStep
public import Gacs.Paper.Uniform.LiveBill

/-! §19.5. Repeated physical calls at one age contribute exactly one
copy or check on the watched bits. The two side terminals come
from the frozen Retrieve latch, so their stability is explicit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

def pins (x y : Thread) := ∀ j, x (Ribbon.adj j) = y (Ribbon.adj j)

def runs (f : Action) (x y : Thread) := ∀ k, needed k → y k = f x k

def repeats (f : Action) :=
  ∀ x y, runs f x y → pins x y → ∀ k, needed k → f y k = f x k

theorem same : repeats id := fun _ _ h _ k a => h k a

theorem copying {a b : ℕ} (h : needed a ∨ ∃ j, a = Ribbon.adj j) : repeats (transfer a b) := by
  intro x y r l k q
  have u : y a = x a := by
    rcases h with g|⟨j,rfl⟩
    · simpa [transfer] using r a g
    · exact (l j).symm
  by_cases e : k = b
  · simp [transfer,e,u]
  simp [transfer,e,r k q]

theorem counting {a : ℕ} (h : a ≤ 3) : repeats (tallyInto a) := by
  intro x y r _ k q
  by_cases e : k = 2*a
  · have g : ∀ j, 38 ≤ j → j ≤ 42 → y j = x j := by
      intro j l b
      have m : needed j := by unfold needed watch; omega
      rw [r j m,tallyInto,ite_eq_right (by omega)]
    simp only [tallyInto,ite_eq_left e,g 38 (by decide) (by decide),
      g 40 (by decide) (by decide),g 42 (by decide) (by decide)]
  simp [tallyInto,e,r k q]

theorem cycle {b : ℕ → Thread} {l t : ℕ} {f : Action} (future : l < t)
    (frozen : ∀ j, l ≤ j → j < t → pins (b l) (b j))
    (step : ∀ j, l ≤ j → j < t → runs f (b j) (b (j+1))) (h : repeats f) :
    runs f (b l) (b t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (Nat.le_of_lt_succ future).eq_or_lt with rfl|p
    · exact step _ le_rfl (by omega)
    have prev := ih p (fun _ a y => frozen _ a (by omega)) (fun _ a y => step _ a (by omega))
    intro k q
    exact (step t p.le (by omega) k q).trans (h _ _ prev (frozen _ p.le (by omega)) k q)

def day (v : Visit) := date v.s v.addr

def shifted (v : Visit) (x : ℕ → Thread) (t : ℕ) := x (day v t)

structure Flow (v : Visit) (x : ℕ → Thread) : Prop where
  calls : Follows v x
  located : Wave.inside v.s v.addr
  paid : calendarFee v.setup ≤ v.s.plan.R
  stable : ∀ t, day v v.s.compute ≤ t → t < 132*v.s.process →
    pins (shifted v x v.s.compute) (x t)

namespace Flow
variable {v : Visit} {x : ℕ → Thread} (z : Flow v x)
include z

theorem interval {l t : ℕ} {f : Action}
    (start : v.s.compute ≤ l) (stop : t + v.s.Q ≤ v.s.process) (positive : l < t)
    (run : ∀ a, l ≤ a → a < t → perform v (clock v.s a) = f) (rep : repeats f) :
    runs f (shifted v x l) (shifted v x t) := by
  have boundary : day v t ≤ 132*v.s.process := by
    have h := sides _ _ z.located
    unfold day date; omega
  have ordered {a b : ℕ} (p : a ≤ b) : day v a ≤ day v b := by unfold day date; omega
  have p : day v l < day v t := by unfold day date; omega
  apply cycle (b := x) p _ _ rep
  · intro j a g m
    exact (z.stable _ (ordered start) (p.trans_le boundary) m).symm.trans
      (z.stable _ ((ordered start).trans a) (g.trans_le boundary) m)
  intro j a g
  have d : l ≤ Wave.count v.s v.addr j ∧ Wave.count v.s v.addr j < t := by
    unfold day date at a g; unfold Wave.count; omega
  have w := z.calls j (start.trans d.1) (g.trans_le boundary)
  rw [run _ d.1 d.2] at w
  exact w

end Flow

end
end Gacs.Paper.Uniform.Live.Systematic
