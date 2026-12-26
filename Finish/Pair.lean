module

public import Finish.Axis

/-! CLAUDE_1, 23 December 2026. §§13.6, 17.2. Readings of two linked cells, and of one cell before and after a call.
Both differ by one tick at most, or stand at the two ends of the window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.unusedSectionVars false
open Eleven Twelve Thirteen Fourteen Fifteen
set_option linter.concreteInstances false
variable {s : Level} [z : Shift]

/-- The nearer of two linked cells is read at the same tick or one ahead, unless the window ends between them. -/
theorem pair_on {x y : Cell s} (h : consistentTime x y) (nearer : ahead y x) :
    (x.age.on ≤ y.age.on ∧ y.age.on ≤ x.age.on+1) ∨ (y.age.on = 0 ∧ x.age.on = s.U-1) := by
  have big := long_age s
  have e : y.age.val = x.age.val ∨ y.age.val = x.age.val+1 ∨ (y.age.val = 0 ∧ x.age.val+1 = s.U) := by
    rcases h with (⟨o,_⟩|⟨_,l⟩)|(⟨o,_⟩|⟨_,l⟩)
    · exact (lt_asymm o nearer).elim
    · unfold layer at l; omega
    · exact (lt_asymm o nearer).elim
    unfold cutPair at l; omega
  have up : y.age.on = x.age.on ∨ y.age.on = (x.age.on+1) % s.U := by
    rw [on_mod,on_mod]
    rcases e with e|e|⟨e,f⟩
    · exact .inl (by rw [e])
    · right; rw [Nat.mod_add_mod,e]; congr 1; omega
    right
    rw [Nat.mod_add_mod,show x.age.val+z.back+1 = y.age.val+z.back+s.U by omega,Nat.add_mod_right]
  have lx := on_lt x.age
  rcases up with up|up
  · omega
  by_cases t : x.age.on+1 < s.U
  · rw [Nat.mod_eq_of_lt t] at up; omega
  rw [show x.age.on+1 = s.U by omega,Nat.mod_self] at up
  omega

theorem consistent_swap {x y : Cell s} (h : consistentTime x y) : consistentTime y x :=
  h.imp Or.symm Or.symm

/-- One step of a clock does not lower its reading by more than one, unless the reading turns. -/
theorem on_lower {x y : Age s} (h : |Fourteen.offset x y| ≤ 1) :
    x.on ≤ y.on+1 ∨ (y.on = 0 ∧ x.on = s.U-1) := by
  have h' : |Fourteen.offset x.shown y.shown| ≤ 1 := by rwa [shown_offset]
  have hx := x.shown.isLt
  have hy := y.shown.isLt
  have big := long_age s
  have eq : ((x.shown.val:ℤ)+Fourteen.offset x.shown y.shown : ZMod s.U) = ((y.shown.val:ℤ) : ZMod s.U) := by
    unfold Fourteen.offset Eight.amod
    simp
  have eq' : (((x.shown.val:ℤ)+Fourteen.offset x.shown y.shown : ℤ) : ZMod s.U) =
      ((y.shown.val:ℤ) : ZMod s.U) := by
    push_cast at eq ⊢
    exact eq
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq'
  rw [abs_le] at h'
  have c₁ : c < 2 := by
    by_contra! no
    nlinarith
  have c₂ : -2 < c := by
    by_contra! no
    nlinarith
  change x.shown.val ≤ y.shown.val+1 ∨ (y.shown.val = 0 ∧ x.shown.val = s.U-1)
  have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases this with rfl|rfl|rfl <;> omega

/-- Along a linked stretch whose far end is read clear of both ends of the window, nobody is read near its end. -/
theorem all_deep {f : ℕ → ℕ} {Q U R k : ℕ}
    (two : ∀ n < R, (f n ≤ f (n+1) ∧ f (n+1) ≤ f n+1) ∨ (f (n+1) = 0 ∧ f n = U-1))
    (rim : f R+4*Q < U) (deep : R < f R) (hk : k ≤ R) : f k+4*Q < U := by
  have all : ∀ m ≤ R, R-m < f (R-m) ∧ f (R-m)+4*Q < U := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨deep,rim⟩
    | succ m ih =>
      intro hm
      have prev := ih (by omega)
      have next := two (R-(m+1)) (by omega)
      rw [show R-(m+1)+1 = R-m by omega] at next
      omega
  have := (all (R-k) (by omega)).2
  rwa [show R-(R-k) = k by omega] at this

end Gacs.Paper.Frontier
