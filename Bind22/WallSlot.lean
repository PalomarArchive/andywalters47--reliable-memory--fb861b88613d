module

public import Anchor22.FlankSweep
public import Cut22.Result
public import Bind22.DawnOwnE
public import Bind22.DawnOwnF
public import Bind22.WallEnd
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

/-! From the quiet stretch of a band at an end of the row to a quiet slot, with `Rooted` replaced by the seeds and
`Swept` proved. -/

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

/-- The guard of the count, one dwell after dawn. -/
def guardDate (j : Stage p d) (v : Time) : Time := dawn j v+j.s.high
/-- The date at which the state of the band is read. -/
def readDate (j : Stage p d) (v : Time) : Time := guardDate j v+133*j.s.high
/-- The last date of the count. -/
def lastCount (j : Stage p d) (v : Time) : Time := v+2978835*j.s.high

theorem read_sum (j : Stage p d) (v : Time) : readDate j v = v+51334*j.s.high := by
  unfold readDate guardDate dawn; ring

/-- The outside stands to dusk55, so the band is swept from 51150 dwells after the strike to dusk55. -/
theorem Urgent.end_swept (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q) (deep : 22 ≤ r.length) (snug : e.Snug r)
    (left : e.Apart true) (right : e.Apart false) (seen : e.heldFlanks r a (dusk55 j v)) :
    j.Swept e.y r (eve_w j v) (dusk55 j v) := by
  have held : e.heldFlanks r a (dusk55 j v) := seen
  have last : dusk55 j v ≤ v+60000000*j.s.high := dusk_room55 j v
  have step {x y : Time} (h : x ≤ y) : v+x*j.s.high ≤ v+y*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right h zero_le) _
  have first : v+22*j.s.high+6596*j.s.high ≤ eve_w j v := by
    rw [show v+22*j.s.high+6596*j.s.high = v+6618*j.s.high by ring]
    exact step (by norm_num)
  have over := q.h_over_from_past f init big clear deep snug left right first last held
    (q.center_past f big Contested.clip_clear)
  exact q.h_sole_swept f clear (step (by norm_num)) last held
    (q.h_sole_of_over f init big clear edge deep snug first last held over)

/-- A quiet stretch of 276100 dwells between the guard and F holds five slots in a row without a loss. -/
theorem Urgent.quiet_slot {x : ℝ} (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R)
    (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
    (gd : dawn j v+j.s.high ≤ g) (Td : T ≤ dusk55 j v)
    (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
      PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
    (gx : (g:ℝ) ≤ x) (hi : x+276100*j.s.high ≤ F) (FT : F ≤ T)
    (no : ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w) :
    ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ F := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have at' (m : ℕ) : (slot j v m:ℝ) = v+45490*j.s.high+m*(54475*j.s.high) := by
    unfold slot; push_cast; ring
  have gv : (v:ℝ)+51201*j.s.high ≤ g := by
    have h : (dawn j v+j.s.high:Time) ≤ g := gd
    have h' : ((dawn j v+j.s.high:Time):ℝ) ≤ g := by exact_mod_cast h
    unfold dawn at h'; push_cast at h'; linarith
  have Fv : (F:ℝ) ≤ v+3038815*j.s.high := by
    have h : ((F:Time):ℝ) ≤ (dusk55 j v:Time) := by exact_mod_cast FT.trans Td
    unfold dusk55 at h; push_cast at h; linarith
  have ex : ∃ m : ℕ, x ≤ slot j v m := by
    refine ⟨60,?_⟩
    rw [at']; push_cast; nlinarith
  let m := Nat.find ex
  have hm : x ≤ slot j v m := Nat.find_spec ex
  have one : 1 ≤ m := by
    by_contra h
    have z : m = 0 := by omega
    rw [z,at'] at hm
    push_cast at hm; linarith
  have prev : (slot j v (m-1):ℝ) < x := not_le.mp (Nat.find_min ex (by omega))
  have next : (slot j v m:ℝ) < x+54475*j.s.high := by
    rw [at',Nat.cast_sub one] at prev
    rw [at']; push_cast at prev; linarith
  have stop : ((slot j v (m+4)+3700*j.s.high:Time):ℝ) ≤ x+276075*j.s.high := by
    push_cast
    rw [at'] at next ⊢
    push_cast; linarith
  have stopF : slot j v (m+4)+3700*j.s.high ≤ F := by
    have : ((slot j v (m+4)+3700*j.s.high:Time):ℝ) ≤ F := by linarith
    exact_mod_cast this
  have small : m ≤ 990 := by
    by_contra! h
    have hm' : (991:ℝ) ≤ m := by exact_mod_cast h
    rw [at'] at next
    nlinarith [mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℝ) ≤ 54475*j.s.high)]
  refine ⟨m,one,small,⟨by simp,fun k lk kr bad => ?_⟩,stopF⟩
  obtain ⟨w,date,-,gone,u,su,uw,live⟩ := bad
  have gu : g ≤ u := by
    have : (g:ℝ) ≤ slot j v m := gx.trans hm
    exact (show g ≤ slot j v m by exact_mod_cast this).trans su
  obtain ⟨t,o,loss,uo,ow,-⟩ := q.wall_loss_between_w f init big Td calm gd old lk kr gu uw.le
    (date.2.trans (stopF.trans FT)) (live u ⟨le_rfl,uw⟩) gone
  have after : x < (o:ℝ) := by
    have h₁ : (slot j v m:ℝ) ≤ u := by exact_mod_cast su
    have h₂ : (u:ℝ) < o := by exact_mod_cast uo
    linarith
  have before : (o:ℝ) ≤ (slot j v (m+4)+3700*j.s.high:Time) := by exact_mod_cast ow.trans date.2
  have := no o ⟨o,rfl,k,t,loss,gu.trans_lt uo⟩ after
  linarith

section
variable (span : HitTwelve) (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
  (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (seen : e.heldFlanks r a (dusk55 j v))
  (clean : j.Swept e.y r (eve_w j v) (dusk55 j v)) (lends : j.Lends) (rim : ¬j.RimLate e.y (guardDate j v) (lastCount j v))
include span q f init big clear seen clean lends rim

/-- A quiet slot at the right end, from the seed. -/
theorem Urgent.slot_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (long : r.L+23 ≤ r.R) (free : ∀ k, r.L+21 ≤ k → k < j.s.Q → ¬e.sore k) (seed : e.SeedRight r v (dusk55 j v)) :
    ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ dusk55 j v := by
  have step {x y : Time} (h : x ≤ y) : v+x*j.s.high ≤ v+y*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right h zero_le) _
  have FT : lastCount j v+29371*j.s.high ≤ dusk55 j v := by
    rw [show lastCount j v+29371*j.s.high = v+3008206*j.s.high by unfold lastCount; ring]
    exact step (by norm_num)
  have room : readDate j v+2927501*j.s.high ≤ lastCount j v := by
    rw [read_sum,show v+51334*j.s.high+2927501*j.s.high = v+2978835*j.s.high by ring]; rfl
  have A : Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (readDate j v:ℝ) e.WMem_w e.WTie_w := q.rooted_right f init big seen hR roomL size free le_rfl seed (g:=readDate j v)
    (by rw [read_sum]; exact step (by norm_num))
    (by rw [read_sum,show v+51334*j.s.high+3*j.s.high = v+51337*j.s.high by ring]; exact step (by norm_num))
    (fun k lk kr mem => swept_native_w clean (by rw [read_sum]; exact step (by norm_num))
      (by rw [read_sum]; exact step (by norm_num)) (by omega) kr (kr.trans_le r.inside) mem)
  obtain ⟨x,lo,hi,no⟩ := q.quiet_end_right span f init big clear seen le_rfl clean (g:=guardDate j v) le_rfl lends
    (s:=readDate j v) le_rfl FT rim room hR LR size roomL long free A
  have FT' : lastCount j v ≤ dusk55 j v := le_self_add.trans FT
  obtain ⟨m,one,small,quiet,stop⟩ := q.quiet_slot (T:=dusk55 j v) (g:=guardDate j v) f init big
    (fun kl kr hw h => q.calm_right_w span f init big clear seen le_rfl clean hR LR size (by omega) kl kr hw h)
    le_rfl le_rfl (fun k t w lk kr gw wT org act => old_free clean le_rfl (.inr hR) size lk kr gw wT org act)
    (by
      have h : guardDate j v ≤ readDate j v := le_self_add
      have h' : (guardDate j v:ℝ) ≤ readDate j v := by exact_mod_cast h
      have := j.s.high.coe_nonneg
      linarith) hi FT' no
  exact ⟨m,one,small,quiet,stop.trans FT'⟩

/-- A quiet slot at the left end, from the seed. -/
theorem Urgent.slot_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (long : r.L+23 ≤ r.R) (free : ∀ k, k+22 ≤ r.R → ¬e.sore k) (seed : e.SeedLeft r v (dusk55 j v)) :
    ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ dusk55 j v := by
  have step {x y : Time} (h : x ≤ y) : v+x*j.s.high ≤ v+y*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right h zero_le) _
  have FT : lastCount j v+29371*j.s.high ≤ dusk55 j v := by
    rw [show lastCount j v+29371*j.s.high = v+3008206*j.s.high by unfold lastCount; ring]
    exact step (by norm_num)
  have room : readDate j v+2927501*j.s.high ≤ lastCount j v := by
    rw [read_sum,show v+51334*j.s.high+2927501*j.s.high = v+2978835*j.s.high by ring]; rfl
  have A : Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (readDate j v:ℝ) (fun m => e.WMem_w (-m))
      (fun m => e.WTie_w (1-m)) := q.rooted_left f init big seen hL roomR size free le_rfl seed (g:=readDate j v)
    (by rw [read_sum]; exact step (by norm_num))
    (by rw [read_sum,show v+51334*j.s.high+3*j.s.high = v+51337*j.s.high by ring]; exact step (by norm_num))
    (fun k kr mem => swept_native_w clean (by rw [read_sum]; exact step (by norm_num))
      (by rw [read_sum]; exact step (by norm_num)) (by omega) (by omega) (by omega) mem)
  obtain ⟨x,lo,hi,no⟩ := q.quiet_end_left span f init big clear seen le_rfl clean (g:=guardDate j v) le_rfl lends
    (s:=readDate j v) le_rfl FT rim room hL LR size roomR long free A
  have FT' : lastCount j v ≤ dusk55 j v := le_self_add.trans FT
  obtain ⟨m,one,small,quiet,stop⟩ := q.quiet_slot (T:=dusk55 j v) (g:=guardDate j v) f init big
    (fun kl kr hw h => q.calm_left_w span f init big clear seen le_rfl clean hL size (by omega) kl kr hw h)
    le_rfl le_rfl (fun k t w lk kr gw wT org act => old_free clean le_rfl (.inl hL) size lk kr gw wT org act)
    (by
      have h : guardDate j v ≤ readDate j v := le_self_add
      have h' : (guardDate j v:ℝ) ≤ readDate j v := by exact_mod_cast h
      have := j.s.high.coe_nonneg
      linarith) hi FT' no
  exact ⟨m,one,small,quiet,stop.trans FT'⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
