module

public import Mine.SeamHue
public import Gacs.Paper.S17.WarmRepair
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

/-! An opening that touches a true end of the row. Only one side refills it, so no seam can form, and the
new end cell's clock is bounded by the surviving lip through the joined pairs. The library's repair site then
gives relight without its extra age budget for the damaged end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ} {v a b u w t : Time}
  {r : Rims j.s} {x : ℤ}

/-- Ages change by at most one per pitch away from a surviving pitch n, leftward. -/
theorem layers_left {n s : ℕ} (on : n < j.s.Q) (hs : s ≤ n)
    (low : s < (Seventeen.row j.A x t n).age.on)
    (high : (Seventeen.row j.A x t n).age.on + s < j.s.U-1)
    (joined : ∀ m, m+1 < j.s.Q → joint j.A x t m) :
    (Seventeen.row j.A x t (n-s)).age.on ≤ (Seventeen.row j.A x t n).age.on+s ∧
    (Seventeen.row j.A x t n).age.on ≤ (Seventeen.row j.A x t (n-s)).age.on+s := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨a₀,a₁⟩ := ih (by omega) (by omega) (by omega)
    have link := joined (n-(s+1)) (by omega)
    unfold joint at link
    rw [show n-(s+1)+1 = n-s by omega] at link
    have near := layer_near (same_layer (Thirteen.swap _ _ _ link) (by omega) (by omega))
    omega

/-- The same, rightward. -/
theorem layers_right {n s : ℕ} (hs : n+s < j.s.Q)
    (low : s < (Seventeen.row j.A x t n).age.on)
    (high : (Seventeen.row j.A x t n).age.on + s < j.s.U-1)
    (joined : ∀ m, m+1 < j.s.Q → joint j.A x t m) :
    (Seventeen.row j.A x t (n+s)).age.on ≤ (Seventeen.row j.A x t n).age.on+s ∧
    (Seventeen.row j.A x t n).age.on ≤ (Seventeen.row j.A x t (n+s)).age.on+s := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨a₀,a₁⟩ := ih (by omega) (by omega) (by omega)
    have near := layer_near (same_layer (joined (n+s) (by omega)) (by omega) (by omega))
    rw [show n+(s+1) = n+s+1 by omega]
    omega

/-- A repair site on an opening that reaches a true end gives the two full dwells. -/
theorem Urgent.end_lit (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (tip : (r.L = 0 ∧ r.R < j.s.Q) ∨ (0 < r.L ∧ r.R = j.s.Q)) (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) (seen : e.planted r a (j.warmEnd u r))
    (site : j.RepairSite e.y u r)
    (warm : ∀ k, lip (j:=j) r k → ∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r),
      42 < (Seventeen.row j.A e.y t k).age.on) : e.lit v := by
  have safe := watch_attempt q.hit q.room later last
  have after := observation_starts (j:=j) (r:=r) later
  refine ⟨j.observeAt u r,after,observe_end.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => (cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) (le_self_add.trans observe_end.le))⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) := ⟨h.1,h.2.le.trans observe_end.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  have at' := (le_self_add.trans q.land.near.le).trans bt
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans last⟩ (site.domain f safe date) ?_
  intro k on out _
  have sizes := stages j.s
  have big := q.core.size
  have width := r.ends
  unfold delta at width
  have joined : ∀ m, m+1 < j.s.Q → joint j.A e.y t m := fun m hm => site.joins f safe date hm
  have cap (m) (g : flank (j:=j) r m) : (Seventeen.row j.A e.y t m).age.on + 4*j.s.Q < j.s.U :=
    q.long_young cover g ⟨at',date.2.trans (last.trans q.room.le)⟩ (date.2.trans last)
      (fun n g z d => seen n g z ⟨d.1,d.2.trans date.2⟩)
  change (Seventeen.row j.A e.y t k).age.on + j.s.Q/2 + 1 < j.s.U
  by_cases ext : k < r.L ∨ r.R ≤ k
  · have := cap k ⟨on,ext⟩
    omega
  unfold outer at out
  rcases tip with ⟨l,h⟩|⟨l,h⟩
  · have g : flank (j:=j) r r.R := ⟨h,.inr le_rfl⟩
    have c := cap r.R g
    have lo := warm r.R ⟨g,.inr rfl⟩ t date
    have k₀ : k = 0 := by omega
    have s := (layers_left (s:=r.R) h le_rfl (by omega) (by omega) joined).1
    rw [Nat.sub_self] at s
    subst k₀
    omega
  have g : flank (j:=j) r (r.L-1) := ⟨by have := r.le;omega,.inl (by omega)⟩
  have c := cap (r.L-1) g
  have lo := warm (r.L-1) ⟨g,.inl (by omega)⟩ t date
  have s := (layers_right (n:=r.L-1) (s:=k-(r.L-1)) (by omega) (by omega) (by omega) joined).1
  rw [show r.L-1+(k-(r.L-1)) = k by omega] at s
  omega

/-- With one side only there is nothing to meet: the last field of the repair site is free. -/
theorem end_site (tip : r.L = 0 ∨ r.R = j.s.Q)
    (empty : ∀ i, r.L ≤ i → i < r.R → ¬member j.A (Seventeen.baseAt j.A x i) (purged j.A u))
    (front : Crossing j.A j.issuer j.portal x r (purged j.A u) (j.warmEnd u r))
    (age : ∀ i, r.L ≤ i → i < r.R →
      Seventeen.young j.A (Seventeen.baseAt j.A x i) (purged j.A u) (j.warmEnd u r))
    (old : ∀ i, i+1 < j.s.Q → i+1 < r.L ∨ r.R ≤ i →
      j.earlierBond x i (purged j.A u) (settledAt j.A u r) (j.warmEnd u r)) :
    j.RepairSite x u r :=
  ⟨empty,front,age,old,fun _ _ _ l h => by omega⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.end_lit
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.end_site
