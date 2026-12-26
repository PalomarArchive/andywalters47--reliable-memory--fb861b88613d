module

public import Gacs.Paper.Time19.FirstHit

/-! Follow the first actual germ in the arrival rectangle. Prefer
a genuine gain at the earliest date. If the deadline is reached,
it suffices to retain the incoming size. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base)

def near (f : Layout) (n : ℕ) (x y : ℤ) :=
  x-78*big f n < y ∧ y < x+79*big f n

def incoming (k : ℕ) (u : ℤ) :=
  startsNear p.plan n x u k ∧ live p.orbit n (p.germ n) w ⟨u,k⟩

abbrev size (z : Visit) := lengthAt p.orbit n (p.germ n) w z
abbrev due (z : Visit) := z.date + attempt p.orbit n (p.germ n) w z

def opportunity (z : Visit) (k : ℕ) (u : ℤ) :=
  near p.plan n x u ∧ z.date < k ∧ (k:Time) ≤ due p n w z ∧
    live p.orbit n (p.germ n) w ⟨u,k⟩ ∧
    size p n w z ≤ size p n w ⟨u,k⟩ ∧
    (5 * size p n w z ≤ 4 * size p n w ⟨u,k⟩ ∨ due p n w z < (k:Time)+1)

inductive Tag : ℕ → Visit → Prop where
  | first {k u} : FirstHit (incoming p n x w) k u → Tag 0 ⟨u,k⟩
  | step {i z k u} : Tag i z → FirstHit (opportunity p n x w z) k u → Tag (i+1) ⟨u,k⟩

variable {p n x w} {z y : Visit} {i j : ℕ}

theorem Tag.real (h : Tag p n x w i z) : live p.orbit n (p.germ n) w z := by
  cases h with
  | first a => exact a.now.2
  | step _ a => exact a.now.2.2.2.1

theorem Tag.near (h : Tag p n x w i z) : Chase.near p.plan n x z.site := by
  cases h with
  | first a => exact ⟨a.now.1.1,a.now.1.2.1⟩
  | step _ a => exact a.now.1

theorem Tag.unique (h : Tag p n x w i z) (d : Tag p n x w i y) : z = y := by
  induction h generalizing y with
  | first a =>
    cases d with
    | first b =>
      obtain ⟨rfl,rfl⟩ := a.unique b
      rfl
  | step _ a ih =>
    cases d with
    | step e b =>
      cases ih e
      obtain ⟨rfl,rfl⟩ := a.unique b
      rfl

theorem Tag.prior (h : Tag p n x w j y) (le : i ≤ j) :
    ∃ z, Tag p n x w i z ∧ z.date ≤ y.date := by
  induction h with
  | first a =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_,.first a,le_rfl⟩
  | @step l u t a h d ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact ⟨_,.step h d,le_rfl⟩
    obtain ⟨z,e,time⟩ := ih (Nat.le_of_lt_succ lt)
    exact ⟨z,e,time.trans d.now.2.1.le⟩

theorem Tag.forward (h : Tag p n x w i z) (d : Tag p n x w (i+1) y) :
    z.date < y.date ∧ y.date ≤ due p n w z ∧
    size p n w z ≤ size p n w y ∧
    (5 * size p n w z ≤ 4 * size p n w y ∨ due p n w z < y.date+1) := by
  cases d with
  | step e a =>
    cases h.unique e
    exact ⟨a.now.2.1,a.now.2.2.1,a.now.2.2.2.2⟩

theorem initial (origin : First) (g : Goal) (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ)
    (w : Sample (installed g).base) (h : w ∈ Lift21.pending m (installed g).orbit n x)
    (e : ∃ z, seed m (installed g).orbit n x w z) :
    ∃ z, Tag (installed g) n x w 0 z ∧ z.date ≤ openAt (installed g).plan n 0 := by
  obtain ⟨_,_,d⟩ := firstHit (P := incoming (installed g) n x w) (origin g m n x w h e)
  exact ⟨_,.first d,d.now.1.2.2⟩

end
end Gacs.Paper.Frontier.Time19.Chase
