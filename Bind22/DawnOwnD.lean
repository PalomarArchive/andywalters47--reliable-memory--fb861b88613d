module

public import Gacs.Paper.S17.ScarOpening
public import Bind22.DawnOwnC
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

/-! The seeds of the two end bands, derived in `seeds_of_binds`, and the old part of a row from 26 dwells
after the strike on: pitches that are not sore are tied over the first 109 dwells, and a stretch of them reaching an
end of the row, whose other end stands, keeps its ties. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n lo hi : ℕ} {a b c g o s t u v w x y z E G T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- The seed of a band at the right end of the row. It follows from `seeds_of_binds` and `end_binds_paid`. An own member born at pitch `r.L+21` from its left neighbour, from 26 dwells after the strike on and
standing up to a date by `G`, is tied through to the pitch before the band during its first three dwells. -/
def SeedRight (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) : Prop :=
  ∀ u b T, Restored j.A (Seventeen.baseAt j.A e.y (r.L+21)) false u b T → v+26*j.s.high ≤ b → T ≤ G →
    e.Own_w (r.L+21) b →
    ∀ z ∈ Set.Icc b T, z ≤ b+3*j.s.high → ∀ k, r.L-1 ≤ k → k < r.L+21 → e.tied k z

/-- The seed of a band at the left end of the row. It follows from `seeds_of_binds` and `end_binds_paid`. An own member born at pitch `r.R-22` from its right neighbour, from 26 dwells after the strike on and
standing up to a date by `G`, is tied through to the pitch after the band during its first three dwells. -/
def SeedLeft (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) : Prop :=
  ∀ u b T, Restored j.A (Seventeen.baseAt j.A e.y (r.R-22)) true u b T → v+26*j.s.high ≤ b → T ≤ G →
    e.Own_w (r.R-22) b →
    ∀ z ∈ Set.Icc b T, z ≤ b+3*j.s.high → ∀ k, r.R-22 ≤ k → k < r.R → e.tied k z

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q

/-- A pitch that is not sore stands for 140 dwells after the strike. -/
theorem Urgent.mild_stands (on : k < j.s.Q) (ok : ¬e.sore k) (lo : v ≤ t) (hi : t ≤ v+140*j.s.high) :
    member j.A (Seventeen.baseAt j.A e.y k) t :=
  q.no_loss on (fun h => ok (sore_of_scar h)) (q.land.drySide.le.trans lo) hi

/-- A pitch outside the band stands from the strike to dusk55. -/
theorem Urgent.flank_stands (seen : e.heldFlanks r c (dusk55 j v)) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k)
    (lo : v ≤ t) (hi : t ≤ dusk55 j v) : member j.A (Seventeen.baseAt j.A e.y k) t :=
  seen k ⟨on,out⟩ t ⟨(le_self_add.trans q.land.near.le).trans (q.land.drySide.le.trans lo),hi⟩

include f

/-- Two neighbouring pitches that are not sore are tied for 109 dwells after the strike. -/
theorem Urgent.mild_tied (on : k+1 < j.s.Q) (ok₀ : ¬e.sore k) (ok₁ : ¬e.sore (k+1)) (lo : v ≤ t)
    (hi : t ≤ v+109*j.s.high) : e.tied k t := by
  have hi' : t ≤ v+140*j.s.high := hi.trans (stride (by norm_num) v)
  exact ⟨q.mild_stands (by omega) ok₀ lo hi',q.mild_stands on ok₁ lo hi',
    q.untouchedPair f on (fun h => ok₀ (sore_of_scar h)) (fun h => ok₁ (sore_of_scar h)) ⟨lo,hi⟩⟩

/-- A stretch lo..hi of pitches that are not sore and miss the centre, with an own pitch, whose ends stand from 26
dwells after the strike on or are ends of the row, keeps all its ties from then on. -/
theorem Urgent.old_ties (lh : lo < hi) (hiQ : hi < j.s.Q) (hE : E ≤ v+60000000*j.s.high)
    (ok : ∀ k, lo ≤ k → k ≤ hi → ¬e.sore k)
    (endL : lo = 0 ∨ ∀ y ∈ Set.Icc (v+26*j.s.high) E, member j.A (Seventeen.baseAt j.A e.y lo) y)
    (endR : hi+1 = j.s.Q ∨ ∀ y ∈ Set.Icc (v+26*j.s.high) E, member j.A (Seventeen.baseAt j.A e.y hi) y)
    (own : ∃ m, lo ≤ m ∧ m ≤ hi ∧ e.Own_w m (v+26*j.s.high))
    (calm : ∀ k, lo ≤ k → k ≤ hi → ¬Control.midway j.s (k:ℤ)) :
    ∀ t ∈ Set.Icc (v+26*j.s.high) E, ∀ k, lo ≤ k → k < hi → e.tied k t := by
  refine q.row_holds f lh hiQ (stride (by norm_num) v) hE endL endR own ?_ calm
  intro t ht early k kl kh
  refine q.mild_tied f (by omega) (ok k kl kh.le) (ok (k+1) (by omega) kh) (le_self_add.trans ht.1) (early.trans ?_)
  calc v+26*j.s.high+2*j.s.high = v+28*j.s.high := by ring
    _ ≤ _ := stride (by norm_num) v
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
