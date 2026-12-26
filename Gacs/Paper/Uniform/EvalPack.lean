module

public import Gacs.Paper.Uniform.FixedTable

/-! I → Algorithm 19.7. Assemble a fixed finite panel of
Boolean fields from component expressions. Long tables
increase the charged description, not the stack depth.
This construction never enumerates the variable level. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Table
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f : Sample → ι → Bool}
  (b : ∀ i, Bit (d+1) (fun x => f x i))

def same (v : ι → Bool) :
    (l : List ι) → Gate (d+8) (fun x => ∀ i ∈ l, f x i = v i)
  | [] => (Gate.pure True).rewrite (by simp)
  | i::l =>
    (select (Gate.neg (Bit.eq (b i) (Bit.pure (v i)))) (Num.lit 0) (same v l)).rename
      (by intro x; by_cases h : f x i = v i <;> simp [h])

def matchesAll (v : ι → Bool) : Gate (d+8) (fun x => f x = v) :=
  (same b v Finset.univ.toList).rewrite (by simp [funext_iff])

def collect :
    (l : List (ι → Bool)) → Num (d+10) (fun x => if f x ∈ l then idx (f x) else 0)
  | [] => (Num.lit 0).rename (by simp)
  | v::l => (select (matchesAll b v) (Num.lit (idx v)) (collect l)).rename
      (by intro x; by_cases h : f x = v <;> simp [h])

def build : Wire (d+10) f :=
  (collect b Finset.univ.toList).rename (by simp)

end
end Gacs.Paper.Uniform.Template.Table
