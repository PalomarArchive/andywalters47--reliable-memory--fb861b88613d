module

public import Cont.Rightarm

/-! **What stands in the target body** beside a standing row o: x = o+Q·B. From the clearing time on each cell of the body of x is
weaker than a growth cell to the right, or it is a cell of the right arm of o at its own pitch. The only condition on the body is
`empty`: the rows with a base in [x,x+Q·B) hold no claim. The rows with a base in (o,x) need no condition. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N n : ℕ} {t : Time}

/-- A member holds the claim of its address. -/
theorem member_claim (m : (j.data y t).kind = .member) :
    ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ claim j (y-k*(j.s.B:ℤ)) k t := by
  have law := (j.data y t).core.property
  have key : ∀ z k, pt j z k = y → k = ((j.data y t).repair.addr.val:ℤ) → claim j z k t := by
    intro z k e q
    subst q
    unfold claim
    rw [e]
    exact ⟨m,rfl⟩
  have c := key (y-((j.data y t).repair.addr.val:ℤ)*(j.s.B:ℤ)) _ (by unfold pt; ring) rfl
  have r := claim_range c
  exact ⟨_,r.1,r.2,c⟩

/-- **The kinds in the target body.** -/
theorem kinds_right (sites : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i : ℤ, |i| ≤ j.s.Q → Site j (pt j y i) a N)
    (clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i))
    (late : clearN j ≤ n) (nN : n ≤ N) (fit : clearN j+warmup j ≤ N)
    (empty : ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+2*((j.s.Q:ℤ)*j.s.B) → bare j z (date a n))
    (y0 : o+((j.s.Q:ℤ)-1)*j.s.B < y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)) :
    (j.data y (date a n)).kind.strength < (Kind.growth true).strength ∨
      ((j.data y (date a n)).kind = .growth true ∧ ∃ i : ℤ, 0 ≤ i ∧ i < j.s.Q ∧ y = pt j (o+(j.s.Q:ℤ)*j.s.B) i ∧
        ((j.data y (date a n)).repair.addr.val:ℤ) = i+j.s.Q) := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q2 := two_le j
  rcases lt_or_ge (j.data y (date a n)).kind.strength (Kind.growth true).strength with h|h
  · exact .inl h
  have live : (j.data y (date a n)).kind.live := by
    constructor <;> intro e <;> rw [e] at h <;> exact absurd h (by decide)
  -- not over the end cell of the standing row
  have inX : o+(j.s.Q:ℤ)*j.s.B ≤ y := by
    by_contra! low
    have c := st n nN ((j.s.Q:ℤ)-1) (by omega) (by omega)
    have e := same_place (y := y) c live (by unfold pt; linarith) (by unfold pt; linarith)
    unfold pt at e
    linarith
  by_cases mem : (j.data y (date a n)).kind = .member
  · obtain ⟨k,k0,kQ,c⟩ := member_claim mem
    have k0' : 0*(j.s.B:ℤ) ≤ k*j.s.B := mul_le_mul_of_nonneg_right k0 b.le
    have kQ' : k*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) b.le
    exfalso
    rcases lt_or_ge (y-k*(j.s.B:ℤ)) (o+(j.s.Q:ℤ)*j.s.B) with q|q
    · have := no_claim_beside clean wide st (by linarith) q late nN fit c
      linarith
    · exact empty _ q (by linarith) k c
  · have g : (j.data y (date a n)).kind = .growth true := by
      generalize (j.data y (date a n)).kind = K at h mem ⊢
      revert h mem
      revert K
      decide
    refine .inr ⟨g,?_⟩
    have s1 : sign true = 1 := rfl
    have r := arm_of_row (D := true) (y := y) (sites y inX y1) clean wide st (by rw [s1]; linarith) (by rw [s1]; linarith)
      late nN fit (.inr g)
    rw [s1] at r
    simpa only [one_mul] using r

end
end Gacs.Paper.SteadyBirth.Ext
