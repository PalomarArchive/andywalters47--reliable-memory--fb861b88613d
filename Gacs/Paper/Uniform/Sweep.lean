module

public import Gacs.Paper.Uniform.Traverse

/-! I → F. At the timed output of §9.2, the only semantic
obligation left for this implementation is the finite sweep
program on actual rule text and the three consecutive words. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Scan
open Nine
open Strong (Triple Word)
variable {σ γ : Type} (g : Scan σ γ)

structure Record (σ γ : Type) where
  dir : Bool
  state : σ
  page : Page γ

def initial : Record σ γ := ⟨false,g.start,g.empty⟩

def cycle (p : Bits) (s : ℕ) (r : Record σ γ) : Record σ γ :=
  ⟨!r.dir,g.finish p s r.dir r.state r.page,g.pass p s r.dir r.state r.page⟩

def evaluate (p : Bits) (s n : ℕ) := (g.cycle p s)^[n] g.initial

def clock (s n : ℕ) := 1+n*(s-1)

private theorem compose (x : Config ℤ g.Work) (u v : ℕ) :
    evolve g.localRule x (u+v) = evolve g.localRule (evolve g.localRule x u) v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [Nat.add_succ,evolve,ih];rfl

/-- The initialized scalar input tape evolves to the encoded abstract
sweep state at the exact charged date, including both boundaries. -/
theorem realized (p : Bits) {s : ℕ} (h : 2 ≤ s) (n : ℕ) :
    evolve g.localRule (setup (g.store.width+1) (Nine.letters p) s) (clock s n) =
      let r := g.evaluate p s n
      g.draw p s r.page (launch s r.dir r.state) := by
  induction n with
  | zero => rw [show clock s 0 = 1 by simp [clock]]; exact g.start_row p s
  | succ n ih =>
    rw [show clock s (n+1) = clock s n+(s-1) by simp [clock,Nat.add_mul,Nat.add_assoc],
      g.compose,ih]
    simp only [evaluate,Function.iterate_succ_apply',cycle]
    exact g.traverse p s _ _ _ h

/-- Recover one literal physical output from a finite sweep. -/
theorem observed (p : Bits) {s : ℕ} (h : 2 ≤ s) (n : ℕ) (x : ℤ) (i : inner s x) :
    output g.machine (Nine.letters p) s (clock s n) x = (g.evaluate p s n).page.out x := by
  change evolve g.localRule (setup (g.store.width+1) (Nine.letters p) s) _ x 1 = _
  rw [g.realized p h n]
  exact (congrFun (g.interior_at _ _ _ _ i) 1).trans (g.output_encode ..)

/-- The time charge covers an n-pass program if the actual input
and output positions fit, the sweep program gives the specified bits,
and the wall-to-wall distance fits both §9.2 budgets. -/
theorem computes (p : Bits) (P : Rules) (F : Params) (q c s a n : ℕ)
    (space : s ≤ workSpace c (text P F).length q)
    (init : p.length + (text P F).length + 3*q < s)
    (size : 2 ≤ s) (left : 0 < a) (right : a+q ≤ s)
    (time : clock s n ≤ workTime c (text P F).length q)
    (emit : ∀ (r : Triple q) (i : Fin q),
      (g.evaluate (p ++ formInput P F r) s n).page.out ((a:ℤ)+i.val) =
        binaryLetter (runRules P F r i)) :
    Nine.computes g.machine p P F q c s a := by
  refine ⟨space,fun r => appears_later ?_ time⟩
  refine ⟨by rwa [input_length],left,right,fun i => ?_⟩
  exact (g.observed _ size _ _ (by unfold inner; omega)).trans (emit r i)

end Gacs.Paper.Uniform.Scan
