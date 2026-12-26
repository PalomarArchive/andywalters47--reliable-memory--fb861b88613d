module

public import Finish.Tail
public import Gacs.Paper.S17.ApertureOrigin
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Bind a chain of real grants to its old lip and keep every earlier link under observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

/-- Number of rear links traversed to the nearest old lip. -/
def span {s : Level} (r : Rims s) (k : ℕ) (dir : Bool) :=
  if dir then k+1-r.L else r.R-k

/-- Left coordinate of the n-th physical link behind k. -/
def ix (k : ℕ) (dir : Bool) (n : ℕ) :=
  if dir then k-(n+1) else k+n

/-- A window for proving the first impossibility of a lost fresh
member. Retention here is only the prefix before that first loss. -/
structure StripOn (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) : Prop where
  L : 46 ≤ r.L
  R : r.R+46 ≤ j.s.Q
  inspect : j.watchedRow x a b
  current : Retained j.A x a b
  young : ∀ z, r.L ≤ z → z < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x z) a b
  empty : ∀ z, r.L ≤ z → z < r.R → ¬member j.A (Seventeen.baseAt j.A x z) a
  old : ∀ l, l+1 < j.s.Q → l+1 < r.L ∨ r.R ≤ l →
    ∀ w ∈ Set.Icc a b, j.heldPair x w l
  reserve : ∀ l, lip (j:=j) r l → ∀ w ∈ Set.Icc a b,
    let y := (stateRow j.r j.h x w l).age.on
    delta < y ∧ y+4*j.s.Q < j.s.U
  clear : 100000000000 ≤ j.s.Q ∧ b ≤ a+100000*j.s.high ∧ ∀ l, lip (j:=j) r l → ∀ w,
    a < w+j.s.high → w ≤ b → j.s.Q ≤ tailRoom (atCell j.A ⟨Seventeen.baseAt j.A x l,w⟩)+150002

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi


/-- From each interior seat the lip is in reach of Watch-depth,
and at least one link is needed. -/
theorem StripOn.limit :
    1 ≤ span r k dir ∧ span r k dir ≤ delta ∧ lip (j:=j) r (RecoveryWindow.behind k dir (span r k dir)) := by
  have h := g.L
  have h' := g.R
  have small := r.middle (by omega) (by omega)
  cases dir <;> simp only [span,RecoveryWindow.behind,Bool.false_eq_true,ite_true,ite_false,lip,flank] <;> omega

/-- Every physical link behind the chosen member stays either
inside the received arm or on the same old piece beyond the lip. -/
theorem StripOn.pair (f : funded j.s) (chain : j.chainAt x r a u k dir)
    (au : a ≤ u) (now : u ≤ t) (stop : t ≤ b) (count : n ≤ delta) :
    j.heldPair x t (ix k dir n) := by
  have L := g.L
  have R := g.R
  change n ≤ 21 at count
  have good : ix k dir n+1 < j.s.Q := by cases dir <;> simp [ix] <;> omega
  by_cases out : ix k dir n+1 < r.L ∨ r.R ≤ ix k dir n
  · exact g.old _ good out _ ⟨au.trans now,stop⟩
  have incoming : entryEdge j.A x a u (ix k dir n) := by
    refine chain _ ?_
    cases dir <;> simp [ix] at out ⊢ <;> omega
  obtain ⟨w,before,started⟩ := incoming
  exact priorPair.paid (.inl ⟨w,before.trans now,started⟩) f g.inspect g.current good stop

end Chain
end Stage

end
end Gacs.Paper.Frontier
