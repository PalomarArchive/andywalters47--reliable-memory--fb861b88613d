module

public import Gacs.Paper.Gap15.ServiceTime
public import Gacs.Paper.S14.Recent

/-! G → 15.12 service. Recover the actual sequence of local calls between protected boundary dates. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {S : Type} {h : History ℤ S} {x : ℤ} {a b : Time}

/-- The ordered switching dates through one exposure, including
its first and last observed letters. -/
structure Span (h : History ℤ S) (x : ℤ) (a b : Time) where
  t : ℕ → Time
  n : ℕ
  first : t 0 = a
  last : t n = b
  seen : ∀ i ≤ n, switch h x (t i)
  consecutive : ∀ i < n, Seven.nextSwitch h x (t i) (t (i+1))

/-- Every date in a span is within its two endpoints. -/
theorem Span.member (p : Span h x a b) (i : ℕ) (e : i ≤ p.n) :
    p.t i ∈ Set.Icc a b := by
  have mono : ∀ j ≤ p.n, ∀ k ≤ j, p.t k ≤ p.t j := by
    intro j
    induction j with
    | zero => exact fun _ k w => le_of_eq (congrArg p.t (by omega))
    | succ j ih =>
      intro g k l
      rcases lt_or_eq_of_le l with r|r
      · exact (ih (by omega) k (by omega)).trans (p.consecutive j g).1.le
      · rw [r]
  exact ⟨p.first.ge.trans (mono i e 0 (Nat.zero_le _)),(mono _ le_rfl _ e).trans p.last.le⟩

/-- Include one further switch without admitting intervening
updates or assuming a common grid. -/
def Span.snoc (p : Span h x a b) {v : Time} (q : Seven.nextSwitch h x b v) :
    Span h x a v where
  t i := if i ≤ p.n then p.t i else v
  n := p.n+1
  first := by simp [p.first]
  last := by simp
  seen i l := by split <;> first | apply p.seen; assumption | exact q.2.1
  consecutive i l := by
    rw [ite_eq_left (by omega : i ≤ p.n)]
    split
    · exact p.consecutive i (by omega)
    · rw [show i = p.n by omega,p.last]
      exact q

/-- Regular histories supply every switch in the interval.
The induction measure is the actual finite set through the last
date, so neither a synchronous clock nor a mesh size is required. -/
theorem enumerate {b : Time} (f : finiteSwitches h) (aa : switch h x a) (bb : switch h x b)
    (u : a ≤ b) : Nonempty (Span h x a b) := by
  by_cases w : a = b
  · exact ⟨⟨fun _ => a,0,rfl,w,fun _ _ => aa,fun _ j => False.elim (by omega)⟩⟩
  obtain ⟨v,d,c,k⟩ := prior f (lt_of_le_of_lt zero_le (lt_of_le_of_ne u w)) bb
  have g := k _ (lt_of_le_of_ne u w) aa
  obtain ⟨p⟩ := enumerate f aa d g
  exact ⟨p.snoc c⟩
termination_by (f x b).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun t y => ?_,?_⟩
  · rw [Set.Finite.mem_toFinset] at y ⊢
    exact ⟨y.1.trans c.1.le,y.2⟩
  · intro z
    have q := z ((f x b).mem_toFinset.mpr (show b ≤ b ∧ switch h x b from ⟨le_rfl,bb⟩))
    exact c.1.not_ge (((f x v).mem_toFinset.mp q).1)

end
end Gacs.Paper.Gap15
