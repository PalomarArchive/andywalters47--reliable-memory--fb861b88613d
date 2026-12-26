module

public import Gacs.Paper.Frontier.ReceiptBefore

/-! §19.4. Fix a local deadline. An old offer is adequate if it will have expired by then, or if the reported age passes the printed safe test. Work on the actual stored width even when a source register is malformed. -/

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
variable {s : Level} {z : Latch} {n age : ℕ} {v : Ten.Input View}

def stableAt (s : Level) (n : ℕ) (p : Heard) :=
  p.atAge + Live.quiet s ≤ n ∨ Live.safe s p.age = true

def legalAt (s : Level) (n : ℕ) (z : Latch) :=
  z.receiving = true → ∀ d, stableAt s n (z.port d)

def permitted (s : Level) (n age : ℕ) (p : Offer) :=
  n < age + Live.quiet s → Live.safe s p.age = true

theorem current (ok : stableAt s n (z.port false)) (good : stableAt s n (z.port true))
    (start : Live.margin s ≤ n) : Live.stop s .guarded n z = true := by
  have charged (p : Heard) (h : stableAt s n p) :
      Live.safe s (Live.candidate s .guarded n p).age = true := by
    unfold Live.candidate
    split
    · rfl
    next carry =>
      rcases h with gone|safe
      · exact False.elim (carry (show ((Reading.guarded == Reading.guarded) &&
          Live.stale s n p) = true by simp [Live.stale,gone]; rfl))
      exact safe
  simp [Live.stop,start,charged _ ok,charged _ good]

theorem heardStep (p : Heard) (q : Offer) (h : stableAt s n p) (r : permitted s n age q) :
    stableAt s n (p.accept age q) := by
  simp only [stableAt,Heard.accept]
  split
  · exact (le_or_gt (age+Live.quiet s) n).imp_right r
  exact h

def rawAge (s : Level) (z : ℕ) := (Store.number s).get ((Store.number s).put z)

theorem storedAge (small : (Store.number s).ok n) : rawAge s n = n :=
  (Store.number s).read _ small

theorem storedTime (s : Level) (z : Latch) (d : Bool) :
    ((normalize s z).port d).atAge = rawAge s (z.port d).atAge := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.pair,Store.heard]
  cases d <;> rfl

theorem keptOption {α : Type} (p : Digits α) (q : Option α) :
    p.optional.get (p.optional.put q) = q.map (fun x => p.get (p.put x)) := by
  cases q with
  | none => rfl
  | some x =>
    unfold Digits.optional
    dsimp only
    rw [Bus.low_digit (by decide : 1 < 2),Bus.high_digit (by decide : 1 < 2)]
    rfl

theorem retainedAge (s : Level) (z : Latch) (d : Bool) :
    ((normalize s z).port d).age = (z.port d).age.map (rawAge s) := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.pair,Store.heard]
  cases d <;> exact keptOption _ _

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

