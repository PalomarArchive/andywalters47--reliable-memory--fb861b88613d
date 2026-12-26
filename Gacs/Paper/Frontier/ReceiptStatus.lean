module

public import Gacs.Paper.Frontier.ReceiptTrigger

/-! §19.4. A frozen side with recent age, supported contact and no doom is accepted. A frozen silent side is dropped. At a true stop the lower age threshold also removes the newborn mask. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
variable {s : Level} {z : Latch} {n : ℕ} {d : Bool}

theorem adjacency (s : Level) (z : Latch) (d : Bool) :
    ((normalize s z).port d).adj = (z.port d).adj := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.pair,Store.heard,
    Digits.flag.read _ trivial]
  cases d <;> rfl

theorem death (s : Level) (z : Latch) (d : Bool) :
    ((normalize s z).port d).doomed = (z.port d).doomed := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.pair,Store.heard,
    Digits.flag.read _ trivial]
  cases d <;> rfl

def activeAt (s : Level) (n : ℕ) (d adj : Bool) (z : Latch) :=
  z.receiving = true → (z.port d).age.isSome = true ∧ n < (z.port d).atAge + Live.quiet s ∧
    (z.port d).adj = adj ∧ (z.port d).doomed = false

def absentAt (s : Level) (n : ℕ) (d : Bool) (z : Latch) :=
  z.receiving = true → (z.port d).atAge + Live.quiet s ≤ n ∨
    (z.port d).age.isSome = false ∧ (z.port d).adj = false

def pins (s : Level) (d live adj : Bool) (z : Latch) :=
  covered s d z = live ∧ (z.port d).adj = adj

theorem stampedBounds (h : Live.stop s .guarded n z = true) :
    Live.margin s ≤ n ∧ ∀ d, Live.safe s ((frozen s n z).port d).age = true := by
  simp only [Live.stop,show (Reading.guarded == .literal) = false by rfl,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,fun d => by cases d;exact h.1.2;exact h.2⟩

theorem activePin {adj : Bool} (h : activeAt s n d adj z)
    (live : z.receiving = true) (gate : Live.stop s .guarded n z = true) :
    pins s d true adj (frozen s n z) := by
  obtain ⟨present,short,contact,no⟩ := h live
  have old : (frozen s n z).port d = z.port d := by
    simp [frozen,Live.candidate,Live.stale,short.not_ge]
  have within := (stampedBounds gate).2 d
  rw [old] at within
  refine ⟨?_,old ▸ contact⟩
  unfold covered
  rw [old]
  cases e : (z.port d).age with
  | none => rw [e] at present; contradiction
  | some q =>
    rw [e] at within
    have above : Live.margin s < q ∧ q + Live.margin s ≤ s.process := of_decide_eq_true within
    simp [Live.mask,e,no,above.1.le.not_gt]

theorem absentPin (h : absentAt s n d z) (live : z.receiving = true) :
    pins s d false false (frozen s n z) := by
  unfold pins covered frozen
  dsimp only
  unfold Live.candidate
  split
  · exact ⟨rfl,rfl⟩
  next fresh =>
    rcases h live with expired|⟨none,off⟩
    · simp [Live.stale,expired] at fresh;contradiction
    exact ⟨by cases e : (z.port d).age <;> first | rfl | rw [e] at none;contradiction,off⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

