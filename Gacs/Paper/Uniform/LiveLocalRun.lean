module

public import Gacs.Paper.Uniform.LiveLocalLaw

/-! §18.5. The stamp evolution is a *derived* recurrence.
Age zero here is the state just after the leg's clear. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def push (c : Copy) (i : ℤ) (o u f : Letter) :=
  (c.post (loc c i) o f).getD (c.move (loc c i) o u f)

def nextStamp (c : Copy) (i : ℤ) (o u f : Letter) :=
  (push c i o u f).replace o

structure Run (Q N : ℕ) (c : Copy) (r : ℕ → ℤ → Letter) : Prop where
  direct : Direct Q c
  initial : ∀ i, r 0 i = none
  outside : ∀ t i, ¬here Q c i → r t i = none
  day : ∀ t, t < N → ∀ i, here Q c i →
    r (t+1) i = nextStamp c i (r t i) (r t (i-1)) (r t (i+1))

def routeLine (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (c : Copy)
    (t : ℕ) (i : ℤ) := stream v d x (n+1+t) c (axis c.travel i)

def Schedule (v : Literal p m) (y : Wave.Triple s) (n N : ℕ) (c : Copy) :=
  ∀ k, k ≤ N → Day v y (n+k) ⟨c,k⟩

theorem evolution {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (a : Direct s.next.Q c) (b : Schedule v y n N c) :
    Run s.next.Q N c (routeLine v d x n c) := by
  have outside : ∀ t i, ¬here s.next.Q c i → routeLine v d x n c t i = none := by
    intro t i off
    exact ite_eq_right off
  refine ⟨a,?_,outside,?_⟩
  · intro i
    by_cases g : here s.next.Q c i
    · exact reset h reads (show inside s.next (axis c.travel i) from g) (b 0 (Nat.zero_le _)) rfl
    exact outside 0 i g
  intro t k i j
  let z := axis c.travel i
  have u := b (t+1) k
  rw [show n+(t+1) = n+1+t by omega] at u
  have b₀ := stamp h reads (show inside s.next z from j) u (by simp)
    a.moving _ rfl (moveValid v d x z (n+1+t) a)
  unfold nextStamp push loc routeLine
  rw [ahead,behind,show n+1+(t+1)=n+1+t+1 by omega]
  exact b₀

theorem fits_at (j : here Q c i) (z : Stamp) :
    Live.before .guarded ⟨loc c i,0,true,true,false,false,false⟩ c.travel true (some z) c.travel =
      decide (i ≤ axis c.travel z.target) := by
  have p := plain j
  have e : (Live.Reading.guarded == .literal) = false := by rfl
  unfold Live.before
  simp only [e,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold axis at *
  cases f : c.travel <;> simp [f,dir] at * <;> omega

theorem targeted (j : here Q c i) (z : Stamp) :
    (z.target == loc c i) = decide (axis c.travel z.target = i) := by
  have p := plain j
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  unfold axis at *
  cases f : c.travel <;> simp [f] at * <;> omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

