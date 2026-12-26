module

public import Gacs.Paper.Uniform.Syntax
public import Gacs.Paper.S20.Control

/-! I → F, §§9.2, 11.6 and 19.5. One fixed cellular evaluator,
one unchanged literal rule template, and one coefficient. The
time and space depend only on lengths and the scalar word width.
Only the names' values vary from level to level. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Process
noncomputable section

def program (P : Rules) (W : ℕ) : Twenty.Source :=
  ⟨device,startText P,P,coefficient P W⟩

def params (q : ℕ) (H : Params) : Params := digits q :: H
def extent (P : Rules) (H : Params) (q : ℕ) :=
  lengthBound P (text P (params q H)).length q + 1

def charge (P : Rules) (H : Params) (W q : ℕ) :=
  workTime (coefficient P W) (text P (params q H)).length q

/-- The width restriction is a statement about the narrow
argument, including its symbolic copy descriptors. It excludes
the actual payload and wide mail fields. -/
def narrow (P : Rules) (H : Params) (W q : ℕ) :=
  q ≤ W*((text P (params q H)).length+1)^2

theorem uniform (P : Rules) (H : Params) (W q : ℕ) (pos : 0 < q)
    (h : narrow P H W q) (e : wellFormed P (params q H) q) :
    Nine.computes (program P W).machine (program P W).interpr P (params q H) q
      (program P W).cost (extent P H q) 1 := by
  let n := (text P (params q H)).length
  have j : (rules.write P).length + q ≤ lengthBound P n q := by
    apply le_trans _ (base_length P n q)
    unfold n
    rw [text_length]; omega
  exact computes P H q _ _ (base_length _ _ _) (space_price P n q W) (time_price P pos h)
    (fun r _ i => instruction_fits (e _ i) i j r (expression_space i _ q pos))
    (fun r _ i => instruction_filled (e _ i) r)

/-- This is the program side of the real strip check. Both
colony inequalities remain attached to the enclosing frame. -/
theorem compiled {s : Twelve.Level} {A : SelfOrg.Layer} (P : Rules) (H : Params) (W : ℕ)
    (f : Twenty.Frame s A) (eq : f.params = params f.n H)
    (tape : f.space = extent P H f.n) (start : f.pos = 1)
    (t : charge P H W f.n ≤ f.time) (pos : 0 < f.n)
    (h : narrow P H W f.n) (e : wellFormed P (params f.n H) f.n) :
    Twenty.compiled (program P W) f := by
  unfold Twenty.compiled
  rw [eq,tape,start]
  exact ⟨uniform P H W _ pos h e,t⟩

end
end Gacs.Paper.Uniform
