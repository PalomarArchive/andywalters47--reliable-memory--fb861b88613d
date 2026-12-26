module

public import Bind22.FeedStubB
public import Bind22.WallReal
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

/-! The quiet stretch of a band at an end of the row, in both cases: the last 22 pitches stand linked at the start
(`quiet_stub_right`), or they do not (`gone_quiet`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
theorem ladder_mono {k m n : ℕ} (h : m ≤ n) : ladder m k ≤ ladder n k := by
  unfold ladder
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

theorem fall_cost {n : ℕ} (h : n ≤ 42) : sinkPrice 2536 n 1 ≤ 2531744 := by
  rw [←sinkPrice_42]
  have a : (ladder n 1:ℝ) ≤ ladder 42 1 := by exact_mod_cast ladder_mono h
  have b : (ladder n (1+1):ℝ) ≤ ladder 42 (1+1) := by exact_mod_cast ladder_mono h
  unfold sinkPrice
  linarith
end Gacs.Paper.Frontier.Front

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n P N : ℕ} {a b c g o s t u v w z E T F : Time} {x : ℝ}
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
include q f init big clear seen Td clean calm gd old lends gs ET

/-- The last 22 pitches do not stand linked at s+h: from some date on nothing in the band is lost. -/
theorem Urgent.quiet_gone_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : ¬Front.Stub (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) ((s+j.s.high:Time):ℝ) e.WTie_w)
    (FE : F+12100*j.s.high ≤ E) (rim : ¬j.RimLate e.y g F) (room : s+2537795*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+j.s.high ≤ x ∧ x ≤ s+2537795*j.s.high ∧ ∀ w, e.lostDate r v T g w → ¬x < w := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  have FT : F ≤ T := (le_self_add.trans FE).trans ET'
  have FE' : (F:ℝ)+12100*j.s.high ≤ E := by exact_mod_cast FE
  have room' : (s:ℝ)+2537795*j.s.high ≤ F := by exact_mod_cast room
  have cost := mul_le_mul_of_nonneg_right (Front.fall_cost (n:=((r.R:ℤ)-r.L).toNat) (by omega)) hp.le
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  obtain ⟨y,p,q',none⟩ := Front.gone_quiet W (q.wall_slow_w f init big clear seen Td clean gd gs') ties
    (q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_at_w f init big clear seen Td clean calm gd old lends gs ET hR) (by exact_mod_cast gs') (by exact_mod_cast ET')
    (q.wall_causes_right_w f init big clear seen Td clean calm gd old lends gs hR roomL ties) (by exact_mod_cast LR)
    (by exact_mod_cast size) (σ:=((s+j.s.high:Time):ℝ)) (F₀:=(F:ℝ)) (P:=2536) (by push_cast; linarith) (by norm_num) FE' stub
    (fun x k sx xF full no => by
      have := q.wall_fill (P:=2536) (N:=k) (k:=j.s.Q-1) (F:=F) (x:=x) f init big clear seen Td clean calm gd old
        (.inr (by omega)) le_rfl FT rim ((real_le.mp gs').trans sx) (by exact_mod_cast xF) (by
          have sub : (Finset.Ico r.L r.R).filter (fun n : ℕ => ¬e.WMem_w (n:ℤ) x) ⊆ Finset.Ico (r.R-k) r.R := by
            intro n hn
            obtain ⟨hb,away⟩ := Finset.mem_filter.mp hn
            obtain ⟨l,h⟩ := Finset.mem_Ico.mp hb
            refine Finset.mem_Ico.mpr ⟨?_,h⟩
            by_contra! lt
            exact away (full n (by omega) (by omega))
          have := Finset.card_le_card sub
          rw [Nat.card_Ico] at this
          omega)
        (fun n t w d a b => no n t w d a (by exact_mod_cast b)) (by have := row_pos_w j; omega)
      have e₁ : (r.R:ℤ)-1 = ((j.s.Q-1:ℕ):ℤ) := by have := row_pos_w j; omega
      rw [e₁]
      exact_mod_cast this)
    (by push_cast; linarith)
  push_cast at p q'
  refine ⟨y,p,by linarith,fun w l => ?_⟩
  obtain ⟨n,t,h⟩ := lost_right.mpr l
  exact none n t w h

/-- The same at the left end. -/
theorem Urgent.quiet_gone_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : ¬Front.Stub (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) ((s+j.s.high:Time):ℝ) (fun m => e.WTie_w (1-m)))
    (FE : F+12100*j.s.high ≤ E) (rim : ¬j.RimLate e.y g F) (room : s+2537795*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+j.s.high ≤ x ∧ x ≤ s+2537795*j.s.high ∧ ∀ w, e.lostDate r v T g w → ¬x < w := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  have FT : F ≤ T := (le_self_add.trans FE).trans ET'
  have FE' : (F:ℝ)+12100*j.s.high ≤ E := by exact_mod_cast FE
  have room' : (s:ℝ)+2537795*j.s.high ≤ F := by exact_mod_cast room
  have cost := mul_le_mul_of_nonneg_right (Front.fall_cost (n:=(1-(r.L:ℤ)-(1-(r.R:ℤ))).toNat) (by omega)) hp.le
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have H := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have F' : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (- -m))
      (fun m => e.WTie_w (1-(1-m))) (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
      (fun m => e.WBorn_w r s E false (- -m)) (fun m => e.WBorn_w r s E true (- -m)) := by
    simpa only [sub_sub_cancel,neg_neg] using H
  obtain ⟨y,p,q',none⟩ := Front.gone_quiet W.flip (q.wall_slow_w f init big clear seen Td clean gd gs').flip ties.flip
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) F'
    (q.wall_at_flip_w f init big clear seen Td clean calm gd old lends gs ET hL) (by exact_mod_cast gs') (by exact_mod_cast ET')
    (q.wall_causes_left_w f init big clear seen Td clean calm gd old lends gs hL roomR ties) (by omega)
    (by omega) (σ:=((s+j.s.high:Time):ℝ)) (F₀:=(F:ℝ)) (P:=2536) (by push_cast; linarith) (by norm_num) FE' stub
    (fun x k sx xF full no => by
      have := q.wall_fill (P:=2536) (N:=k) (k:=0) (F:=F) (x:=x) f init big clear seen Td clean calm gd old
        (.inl (by omega)) le_rfl FT rim ((real_le.mp gs').trans sx) (by exact_mod_cast xF) (by
          have sub : (Finset.Ico r.L r.R).filter (fun n : ℕ => ¬e.WMem_w (n:ℤ) x) ⊆ Finset.Ico r.L (r.L+k) := by
            intro n hn
            obtain ⟨hb,away⟩ := Finset.mem_filter.mp hn
            obtain ⟨l,h⟩ := Finset.mem_Ico.mp hb
            refine Finset.mem_Ico.mpr ⟨l,?_⟩
            by_contra! lt
            have := full (-(n:ℤ)) (by omega) (by omega)
            exact away (by simpa only [neg_neg] using this)
          have := Finset.card_le_card sub
          rw [Nat.card_Ico] at this
          omega)
        (fun n t w d a b => no (-n) t w (by simpa only [neg_neg] using d) a (by exact_mod_cast b)) (row_pos_w j)
      have e₁ : -(1-(r.L:ℤ)-1) = ((0:ℕ):ℤ) := by omega
      show e.WMem_w (-(1-(r.L:ℤ)-1)) _
      rw [e₁]
      exact_mod_cast this)
    (by push_cast; linarith)
  push_cast at p q'
  refine ⟨y,p,by linarith,fun w l => ?_⟩
  obtain ⟨n,t,h⟩ := lost_right.mpr l
  exact none (-n) t w (by simpa only [neg_neg] using h)

/-- The quiet stretch of a band at the right end of the row, at most 42 wide. Its inputs: the band is settled at s
(`ties`), and `dry`, `rim`. -/
theorem Urgent.quiet_wall_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+29300*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high) (dry : e.settledMid r s F)
    (rim : ¬j.RimLate e.y g F)
    (room : s+2876901*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have room' : (s:ℝ)+2876901*j.s.high ≤ F := by exact_mod_cast room
  by_cases stub : Front.Stub (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) ((s+j.s.high:Time):ℝ) e.WTie_w
  · have ss : s ≤ s+j.s.high := le_self_add
    obtain ⟨x,p,l,no⟩ := q.quiet_stub_right (P:=2536) (s:=s+j.s.high) (E:=E) (F:=F) f init big clear seen Td clean calm gd old
      lends (gs.trans ss) ET le_rfl (by norm_num) hR LR size roomL
      (fun a b c => ties a b ((real_le.mp ss).trans c)) stub FE
      (span.trans (add_le_add_left ss _)) (fun c b sc => dry c b (ss.trans sc))
      (fun h => rim (h.wider ((le_self_add.trans gs).trans ss) le_rfl))
      (by rw [Front.due''_2536]; push_cast; linarith)
    exact ⟨x,by push_cast at p; linarith,l,no⟩
  obtain ⟨x,p,l,no⟩ := q.quiet_gone_right f init big clear seen Td clean calm gd old lends gs ET hR LR size roomL ties stub
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans FE) rim
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room)
  exact ⟨x,p,by linarith,fun w h xw => (no w h xw).elim⟩

/-- The same at the left end. -/
theorem Urgent.quiet_wall_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+29300*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high) (dry : e.settledMid r s F)
    (rim : ¬j.RimLate e.y g F)
    (room : s+2876901*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have room' : (s:ℝ)+2876901*j.s.high ≤ F := by exact_mod_cast room
  by_cases stub : Front.Stub (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) ((s+j.s.high:Time):ℝ) (fun m => e.WTie_w (1-m))
  · have ss : s ≤ s+j.s.high := le_self_add
    obtain ⟨x,p,l,no⟩ := q.quiet_stub_left (P:=2536) (s:=s+j.s.high) (E:=E) (F:=F) f init big clear seen Td clean calm gd old
      lends (gs.trans ss) ET le_rfl (by norm_num) hL LR size roomR
      (fun a b c => ties a b ((real_le.mp ss).trans c)) stub FE
      (span.trans (add_le_add_left ss _)) (fun c b sc => dry c b (ss.trans sc))
      (fun h => rim (h.wider ((le_self_add.trans gs).trans ss) le_rfl))
      (by rw [Front.due''_2536]; push_cast; linarith)
    exact ⟨x,by push_cast at p; linarith,l,no⟩
  obtain ⟨x,p,l,no⟩ := q.quiet_gone_left f init big clear seen Td clean calm gd old lends gs ET hL LR size roomR ties stub
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans FE) rim
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room)
  exact ⟨x,p,by linarith,fun w h xw => (no w h xw).elim⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
