module

public import Gacs.Paper.Frontier.ReceiptHistory

/-! §19.4. Local contact criterion derived from actual reads, including the alternative in which the low row was already sealed. The safe-age premise is restricted to the final quiet interval. No candidate register value is assumed after the low row. -/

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

def correct (s : Level) (d : Bool) (want : Option Bool) (z : Latch) :=
  pins s d want.isSome (want.getD false) z

def traffic (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool)
    (want : Option Bool) (n : ℕ) :=
  ((memory j o i lo).latch.receiving = false → correct j.s d want (memory j o i lo).latch) ∧
  (∀ ⦃w u t⦄, Read j o lo hi i w u t → Live.margin j.s ≤ heightAt j o i w →
    heightAt j o i w ≤ n+1 → (memory j o i w).latch.receiving = true →
    match want with
    | none => silentSince j o lo hi i d w
    | some addrBit => heardSince j o lo hi i d addrBit w)

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {n : ℕ} {v : Time} {d : Bool} {want : Option Bool}

include b on
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

