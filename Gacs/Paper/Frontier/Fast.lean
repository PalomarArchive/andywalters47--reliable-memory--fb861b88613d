module

public import Gacs.Paper.Frontier.Snapshot
public import Gacs.Paper.S15.Cut
public import Gacs.Paper.S17.LastPrice

/-! G → F. Build the actual lower-period witness of §20 from clock links and their net number of Finish crossings. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

namespace Run
variable {S D : Type} {A : Scene s S D}
    {i j : Event} {ps : List Event} {w : S → Counter p₁}

def cut (x y : Age s) : ℤ :=
  if x.val = s.U-1 ∧ y.val = 0 then 1 else
  if x.val = 0 ∧ y.val = s.U-1 then -1 else 0

def neighboring (x y : Age s) :=
  (x.val = s.U-1 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = s.U-1) ∨
   |(y.val:ℤ)-x.val| ≤ 1

/-- Each actual clock reset adds a turn. A reverse crossing
subtracts a turn, so a repaired scar cannot be counted twice. -/
theorem unroll (x y : Age s) (e : neighboring x y) :
    Fourteen.offset x y = (y.val:ℤ)-x.val+cut x y*s.U ∧
    |Fourteen.offset x y| ≤ 1 := by
  have := long_age s
  unfold cut
  split
  · rename_i a
    rw [(cut_offset a.1 a.2).1,abs_le]
    omega
  split
  · rename_i a
    rw [(cut_offset a.2 a.1).2,abs_le]
    omega
  have h := (e.resolve_left (by assumption)).resolve_left (by assumption)
  rw [abs_le] at h
  rw [Fourteen.direct_offset _ _ (by omega) (by omega),abs_le]
  omega

def ordinary (A : Scene s S D) (w : S → Counter p₁) (i j : Event) :=
  Seventeen.LastPrice (ageAt A i) (ageAt A j) (timerAt A w i) (timerAt A w j) ∨
  ∃ b : Ten.Input (Cell s), b.center = atCell A i ∧
    (Seventeen.shoulderMarch b (timerAt A w i)).1.age = ageAt A j ∧
    (Seventeen.shoulderMarch b (timerAt A w i)).2 = timerAt A w j

def changes (A : Scene s S D) (w : S → Counter p₁) : Event → List Event → ℕ
  | _,[] => 0
  | i,j::ps => (if ordinary A w i j then 0 else 1) + changes A w j ps

def net (A : Scene s S D) : Event → List Event → ℤ
  | _,[] => 0
  | i,j::ps => cut (ageAt A i) (ageAt A j) + net A j ps

/-- The actual March timer has no excess. Even an arbitrary
pair of phases on one other unit link costs at most two cycles. -/
theorem write_cost (d : neighboring (ageAt A i) (ageAt A j)) :
    excess (ageAt A i) (ageAt A j) (timerAt A w i) (timerAt A w j) ≤
      2*p₁*(if ordinary A w i j then 0 else 1) := by
  split
  · rename_i h
    rcases h with e|⟨b,eq,a,t⟩
    · rw [e.no_cost]
      exact Nat.zero_le _
    have k := Seventeen.no_cost b (timerAt A w i)
    rw [a,t,eq] at k
    rw [show (atCell A i).age = ageAt A i from rfl] at k
    rw [k]
    exact Nat.zero_le _
  have a := abs_le.mp (unroll _ _ d).2
  have b := used_lt (timerAt A w j)
  unfold excess
  norm_num [p₁,p₀] at *
  omega

def testedLink (A : Scene s S D) (i j : Event) :=
  neighboring (ageAt A i) (ageAt A j) ∧ dwellTest A i j ∧ ¬transfers A i j

/-- Sum ordinary and exceptional links on the same physical
trace. The excess estimate does not assume the timing claim. -/
theorem sum (a : Chain (testedLink A) i ps j) :
    ageProgress A i ps = (ageAt A j).val - ((ageAt A i).val:ℤ) + net A i ps*s.U ∧
    extra A w i ps ≤ 2*p₁*changes A w i ps := by
  induction a with
  | nil => simp [ageProgress,net,extra,changes]
  | @step i l j path f _ ih =>
    constructor
    · rw [ageProgress,net,ageStep,(unroll _ _ f.1).1,ih.1]
      ring
    rw [changes,extra,mul_add]
    exact Nat.add_le_add (write_cost f.1) ih.2

end Run

/-- The part of G required when one decoded period ends:
the trace, its elementary checks and an observed forward turn.
Recovery is allowed, but every non-March clock is counted. -/
structure Cycle (r : Reader s L U) (h : History ℤ L.S) (c : Controls r)
    (M : Ten.Rob L.S L.D) (u v : Time) where
  i : Event
  j : Event
  path : List Event
  beginAt : u ≤ i.t
  finishAt : j.t ≤ v
  trace : TraceBudget (scene r h c M) i path j
  checked : Chain (Run.testedLink (scene r h c M)) i path j
  forward : 1 ≤ Run.net (scene r h c M) i path
  overlap : (ageAt (scene r h c M) i).val ≤ (ageAt (scene r h c M) j).val + 2*s.Q
  budget : 2*(2*p₁*Run.changes (scene r h c M) c.wait i path) ≤ s.plan.R*s.Q

/-- These §16.4–17.2 cycle witnesses suffice for the lower
dwell half of Clock. Elapsed time is derived from §10 tests. -/
def Cycle.fast (g : Fourteen.passed M h) (k : Cycle r h c M u v) :
    Fast r h c M u v := by
  obtain ⟨a,b⟩ := Run.sum (w := c.wait) k.checked
  refine ⟨k.i,k.j,k.path,k.beginAt,k.finishAt,k.trace,
    weaken k.checked (fun _ _ e => test_charge _ g e.2.1),
    weaken k.checked (fun _ _ e => e.2.2),?_,(Nat.mul_le_mul_left 2 b).trans k.budget⟩
  have f := mul_le_mul_of_nonneg_right k.forward (Int.natCast_nonneg s.U)
  rw [a]
  have := k.overlap
  omega

end
end Gacs.Paper.Frontier
