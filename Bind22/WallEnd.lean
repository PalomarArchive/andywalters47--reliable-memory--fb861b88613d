module

public import Bind22.BandRealE
public import Bind22.WallOld
public import Bind22.WallQuiet
public import Bind22.WallMid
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

/-! The quiet stretch of a band of 22 to 42 pitches at an end of the row, from the state of the band at one date s
(`Rooted`). What is left as input: `Rooted`, `Swept`, `RimLate`, the bound on the strikes and the support rule. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open Gacs.Paper.Frontier.GTargets (HitTwelve)
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c g s t v w E T F : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}
variable (span : HitTwelve) (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
  (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g) (lends : j.Lends)
  (gs : g+133*j.s.high ≤ s) (FT : F+29371*j.s.high ≤ T) (rim : ¬j.RimLate e.y g F)
  (room : s+2927501*j.s.high ≤ F)
include span q f init big clear seen Td clean gd lends gs FT rim room

/-- At the right end. -/
theorem Urgent.quiet_end_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (long : r.L+23 ≤ r.R) (free : ∀ k, r.L+21 ≤ k → k < j.s.Q → ¬e.sore k)
    (A : Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) e.WMem_w e.WTie_w) :
    ∃ x : ℝ, (s:ℝ)+50601*j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧
      ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged := fun kl kr hw h =>
    q.calm_right_w span f init big clear seen Td clean hR LR size (by omega) kl kr hw h
  have old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
      PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t := fun k t w lk kr gw wT org act =>
    old_free clean gd (.inr hR) size lk kr gw wT org act
  let E : Time := F+29300*j.s.high
  have ET : E+71*j.s.high ≤ T := (le_of_eq (by change F+29300*j.s.high+71*j.s.high = _; ring)).trans FT
  have FE : F ≤ E := le_self_add
  have Fd : F ≤ dusk55 j v := (FE.trans (le_self_add.trans ET)).trans Td
  let s₁ : Time := s+200*j.s.high+50400*j.s.high
  have s₁' : s₁ = s+50600*j.s.high := by change s+200*j.s.high+50400*j.s.high = _; ring
  have ss : s ≤ s₁ := s₁' ▸ le_self_add
  have ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (((s+200*j.s.high:Time):ℝ)+50400*j.s.high) (E:ℝ) e.WMem_w e.WTie_w :=
    q.band_right f init big clear seen Td clean calm gd old lends (s₀:=s) (s:=s+200*j.s.high) (E:=E) hR size
    gs le_rfl ET A
  have ties' : Front.Ties (r.L:ℤ) (r.R:ℤ) (s₁:ℝ) (E:ℝ) e.WMem_w e.WTie_w := by
    have same : (s₁:ℝ) = ((s+200*j.s.high:Time):ℝ)+50400*j.s.high := by
      change ((s+200*j.s.high+50400*j.s.high:Time):ℝ) = _
      push_cast
      ring
    rw [same]
    exact @ties
  have gs' : g ≤ s := le_self_add.trans gs
  have vs : v ≤ s := (le_self_add.trans (le_self_add.trans gd)).trans gs'
  have v140 : v+140*j.s.high ≤ s₁ := by
    rw [s₁']
    exact add_le_add vs (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  obtain ⟨x,lo,hi,no⟩ := q.quiet_wall_right f init big clear seen Td clean calm gd old lends (s:=s₁) (E:=E) (F:=F)
    (gs.trans ss) ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ET) hR LR size roomL ties'
    le_rfl (Fd.trans (add_le_add (vs.trans ss) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
    (q.mid_shut f init big clear seen v140 Fd long size
      (.inr ⟨hR,roomL,fun n a o hit => free n a o (sore_of_scar hit)⟩)) rim
    (le_trans (le_of_eq (by rw [s₁']; ring)) room)
  refine ⟨x,?_,hi,no⟩
  rw [s₁'] at lo
  push_cast at lo
  linarith

/-- At the left end. -/
theorem Urgent.quiet_end_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (long : r.L+23 ≤ r.R) (free : ∀ k, k+22 ≤ r.R → ¬e.sore k)
    (A : Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m))) :
    ∃ x : ℝ, (s:ℝ)+50601*j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧
      ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged := fun kl kr hw h =>
    q.calm_left_w span f init big clear seen Td clean hL size (by omega) kl kr hw h
  have old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
      PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t := fun k t w lk kr gw wT org act =>
    old_free clean gd (.inl hL) size lk kr gw wT org act
  let E : Time := F+29300*j.s.high
  have ET : E+71*j.s.high ≤ T := (le_of_eq (by change F+29300*j.s.high+71*j.s.high = _; ring)).trans FT
  have FE : F ≤ E := le_self_add
  have Fd : F ≤ dusk55 j v := (FE.trans (le_self_add.trans ET)).trans Td
  let s₁ : Time := s+200*j.s.high+50400*j.s.high
  have s₁' : s₁ = s+50600*j.s.high := by change s+200*j.s.high+50400*j.s.high = _; ring
  have ss : s ≤ s₁ := s₁' ▸ le_self_add
  have ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (((s+200*j.s.high:Time):ℝ)+50400*j.s.high) (E:ℝ) e.WMem_w e.WTie_w :=
    q.band_left f init big clear seen Td clean calm gd old lends (s₀:=s) (s:=s+200*j.s.high) (E:=E) hL size
    roomR gs le_rfl ET A
  have ties' : Front.Ties (r.L:ℤ) (r.R:ℤ) (s₁:ℝ) (E:ℝ) e.WMem_w e.WTie_w := by
    have same : (s₁:ℝ) = ((s+200*j.s.high:Time):ℝ)+50400*j.s.high := by
      change ((s+200*j.s.high+50400*j.s.high:Time):ℝ) = _
      push_cast
      ring
    rw [same]
    exact @ties
  have gs' : g ≤ s := le_self_add.trans gs
  have vs : v ≤ s := (le_self_add.trans (le_self_add.trans gd)).trans gs'
  have v140 : v+140*j.s.high ≤ s₁ := by
    rw [s₁']
    exact add_le_add vs (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  obtain ⟨x,lo,hi,no⟩ := q.quiet_wall_left f init big clear seen Td clean calm gd old lends (s:=s₁) (E:=E) (F:=F)
    (gs.trans ss) ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ET) hL LR size roomR ties'
    le_rfl (Fd.trans (add_le_add (vs.trans ss) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
    (q.mid_shut f init big clear seen v140 Fd long size
      (.inl ⟨hL,roomR,fun n a hit => free n a (sore_of_scar hit)⟩)) rim
    (le_trans (le_of_eq (by rw [s₁']; ring)) room)
  refine ⟨x,?_,hi,no⟩
  rw [s₁'] at lo
  push_cast at lo
  linarith
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
