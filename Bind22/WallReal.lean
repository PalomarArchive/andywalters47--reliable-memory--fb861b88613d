module

public import Bind22.EarlyFeedC
public import Bind22.PaceFastA
public import Bind22.TollEndD
public import Bind22.WallSplit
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

/-! `gone_quiet` for the real band at an end of the row: when its last 22 pitches do not stand linked at the start, the
losses end in time. The input `fill` is `brim_full_sharp'`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n P N : ℕ} {a b c g o s t u v w z E T F : Time} {x σ : ℝ}
  {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)

include q f init big clear seen Td clean calm gd old in
/-- With at most N empty pitches and no loss, the row is full after N paces. -/
theorem Urgent.wall_fill (near : r.R ≤ 43 ∨ j.s.Q ≤ r.L+43) (hP : 2536 ≤ P) (FT : F ≤ T) (rim : ¬j.RimLate e.y g F)
    (gx : (g:ℝ) ≤ x) (xF : x+P*N*j.s.high ≤ F)
    (few : (Finset.filter (fun k : ℕ => ¬e.WMem_w (k:ℤ) x) (Finset.Ico r.L r.R)).card ≤ N)
    (none : ∀ n t w, e.CentreLost r v T g n t w → x < w → ¬w ≤ x+P*N*j.s.high) (on : k < j.s.Q) :
    e.WMem_w (k:ℤ) (x+P*N*j.s.high) := by
  obtain ⟨x,rfl⟩ := real_date gx
  have gx' : g ≤ x := real_le.mpr gx
  have dx : dawn j v ≤ x := le_self_add.trans (gd.trans gx')
  have eq : ((pace' j P x N : Time):ℝ) = x+P*N*j.s.high := by unfold pace'; push_cast; ring
  rw [←eq] at xF none ⊢
  have xF' : pace' j P x N ≤ F := real_le.mpr xF
  have last := xF'.trans FT
  refine (wmem_iff_w on).mpr (q.brim_full_sharp' hP f init big ⟨near,clear⟩ (t:=pace' j P x N)
    (last.trans (Td.trans (dusk_room55 j v))) (fun n fl z y => seen n fl z ⟨y.1,y.2.trans (last.trans Td)⟩)
    ((dawn_late j v).trans dx) ?_ le_rfl ?_ (clean.shorter ((eve_dawn_w j v).trans dx) last)
    (fun h => rim (h.wider gx' xF')) _ ⟨le_rfl,le_rfl⟩ k on)
  · refine (Finset.card_le_card fun n hn => ?_).trans few
    have hn' : n ∈ (Finset.Ico r.L r.R).filter (fun k => ¬member j.A (Seventeen.baseAt j.A e.y k) x) := hn
    obtain ⟨hb,no⟩ := Finset.mem_filter.mp hn'
    exact Finset.mem_filter.mpr ⟨hb,fun m => no ((wmem_iff_w ((Finset.mem_Ico.mp hb).2.trans_le r.inside)).mp m)⟩
  intro n ln nr bad
  obtain ⟨o,ho,sw,gone,c',xc,co,all⟩ := bad
  obtain ⟨n',t',hD⟩ := lost_right.mpr (q.lost_of_falls_w f init big Td calm gd old ln nr (gx'.trans_lt ho.1)
    (ho.2.trans last) ⟨sw,gone,c',dx.trans xc,co,all⟩)
  exact none n' t' o hD (real_lt.mp ho.1) (real_le.mp ho.2)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
