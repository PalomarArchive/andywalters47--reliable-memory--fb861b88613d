module

public import Gacs.Paper.Amplifier.Travel

/-! Consumer E. Lemma 21.4 passes from
local creation races and one-hop ancestry
to the full interval and color condition
used at the terminal observation. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (o : Orbit b) (w : Sample b) (n : ℕ)

def uniform (u : Image b) (s : Strong.Word 1) (t : Time) (x : ℤ) :=
  ∀ y r d, across b.plan n x y → recent b.plan n t r → see u n w y r = some d →
    d.color = s

/-- A guaranteed return of control and
a unique color on every recent overlapping
body give precisely the required blue tile. -/
theorem controlled_color {s : Strong.Word 1} {t : Time} {x : ℤ}
    (g : control (shown o) w n x t) (p : uniform w n (shown o) s t x) :
    blue (shown o) w s n t x := by
  obtain ⟨k,r,u,y,d,v,l⟩ := g
  exact ⟨k,⟨y,r,d,v,u,l⟩,p⟩

/-- Variant 1 preserves one fixed color
on a tile throughout the charged terminal
time cone, including contacts that predate
the initial observation. -/
theorem lasting (h : markedHistory o n w) (p : replenish (shown o) w n)
    (m : move (shown o) w n) (s : Strong.Word 1) :
    lasts (shown o) w s n := by
  intro x a t j past l k d g
  have r := safe_of_quiet w n k d
  have room : |x-x|+9*(B b.plan.R n:ℤ) ≤ reach b.plan n j := by
    simp only [sub_self,abs_zero,zero_add,reach,add_mul]
    have q : 0 ≤ 12*(j:ℤ)*B b.plan.R n := by positivity
    omega
  have z := g x (by omega)
  refine controlled_color o w n
    (persistent w n o h p (Nat.cast_le.mpr l.le) (local_safe w n r room le_rfl)
      (controlled _ _ _ _ z)) ?_
  intro y v f b₀ e read
  by_cases old : v ≤ a
  · exact z.2.2 y v f b₀ ⟨old,(Nat.cast_lt.mpr l).trans e.2⟩ read
  have dated : n = 0 ∨ (upper b.plan.R n : Time) ≤ a := past.imp_right Nat.cast_le.mpr
  refine rewind w n o h p m r g dated (6*j) ?_ (le_of_not_ge old) e.1 ?_ read
  · unfold across at b₀
    simp only [spaceLeft,reach,add_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf at *
    omega
  · apply e.1.trans
    have y₀ : (t:Time) ≤ a+(j:Time)*upper b.plan.R n := by exact_mod_cast k
    refine y₀.trans_eq ?_
    rw [readSlice,Nat.cast_mul,Nat.cast_ofNat]
    ring

end
end Gacs.Paper.SelfOrg
