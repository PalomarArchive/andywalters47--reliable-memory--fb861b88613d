module

public import Bind22.FeedStubA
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

/-! The quiet stretch of a band at an end of the row whose last 22 pitches stand linked at the start: from `Ties` on
[s,E] and `Stub` at s, a stretch of 276100 dwells without a loss that ends by F. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n P : ℕ} {a b c g o s t u v w x z E T F : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs ET

/-- The quiet stretch of a band at the right end of the row with a standing stub. -/
theorem Urgent.quiet_stub_right (hP : 2536 ≤ P) (P2600 : P ≤ 2600) (hR : r.R = j.s.Q) (LR : r.L < r.R)
    (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) e.WTie_w)
    (FE : F+29300*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (dry : e.settledMid r s F) (rim : ¬j.RimLate e.y s F)
    (room : (s:ℝ)+47*j.s.high+(Front.due'' P 20 22 20 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+47*j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧
      ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  obtain ⟨Z,acc⟩ := q.account_right f init big clear seen Td clean calm gd old lends gs ET hR LR size roomL ties stub
  refine q.quiet_stub_core (φ:=fun k : ℕ => (k:ℤ)) f init big clear seen Td clean calm gd old gs hP P2600
    Nat.cast_injective (fun k lk kr => ⟨by exact_mod_cast lk,by exact_mod_cast kr⟩)
    (fun k kr u => wmem_iff_w (kr.trans_le r.inside)) (fun {k t o} h gw => ⟨k,t,o,rfl,rfl,rfl,h,gw⟩) ?_
    ⟨r.R-1,by omega,by omega,by push_cast [Nat.cast_sub (show 1 ≤ r.R by omega)]; rfl⟩ (by exact_mod_cast size) acc
    (.inr hR) ⟨.inr (by omega),clear⟩ (fun k lk kr => by
      have := (stages j.s).1
      unfold Control.midway center
      omega) FE (le_self_add.trans ET) span dry rim room
  rintro n t w ⟨k,t',w',rfl,-,rfl,h,gw⟩
  exact ⟨k,t',w',rfl,rfl,h,gw⟩

/-- The quiet stretch of a band at the left end of the row with a standing stub. -/
theorem Urgent.quiet_stub_left (hP : 2536 ≤ P) (P2600 : P ≤ 2600) (hL : r.L = 0) (LR : r.L < r.R)
    (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (fun m => e.WTie_w (1-m)))
    (FE : F+29300*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (dry : e.settledMid r s F) (rim : ¬j.RimLate e.y s F)
    (room : (s:ℝ)+47*j.s.high+(Front.due'' P 20 22 20 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+47*j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧
      ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  obtain ⟨Z,acc⟩ := q.account_left f init big clear seen Td clean calm gd old lends gs ET hL LR size roomR ties stub
  refine q.quiet_stub_core (φ:=fun k : ℕ => -(k:ℤ)) f init big clear seen Td clean calm gd old gs hP P2600
    (fun a b h => Nat.cast_injective (neg_inj.mp h)) (fun k lk kr => ⟨by omega,by omega⟩)
    (fun k kr u => by
      show e.WMem_w (- -(k:ℤ)) u ↔ _
      rw [neg_neg]
      exact wmem_iff_w (kr.trans_le r.inside))
    (fun {k t o} h gw => ⟨k,t,o,neg_neg _,rfl,rfl,h,gw⟩) ?_
    ⟨r.L,le_rfl,LR,by ring⟩ (by omega) acc
    (.inl hL) ⟨.inl (by omega),clear⟩ (fun k lk kr => by
      have := (stages j.s).1
      unfold Control.midway center
      omega) FE (le_self_add.trans ET) span dry rim room
  rintro n t w ⟨k,t',w',eq,-,rfl,h,gw⟩
  exact ⟨k,t',w',by omega,rfl,h,gw⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
