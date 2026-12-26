module

public import Middle22.ElderParts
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

/-! The physical band meets the premises of `Front.toll`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- Load of pitch y at the real date z. -/
def Heft (e : j.RecoveryWindow) (y : ℤ) (z : ℝ) : ℕ := e.heft y.toNat z.toNNReal

/-- Pitch y was born at x from its neighbour in direction dir. -/
def Born (e : j.RecoveryWindow) (dir : Bool) (y : ℤ) (x : ℝ) : Prop :=
  ∃ (k : ℕ) (u x' : Time), y = k ∧ x = x' ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x' x'

theorem heft_eq : e.Heft (k:ℤ) (z:ℝ) = e.heft k z := by simp [Heft]

/-- The neighbour in direction dir, the link to it, and the link beyond it. -/
def kinOf (dir : Bool) (y : ℤ) : ℤ := if dir then y+1 else y-1
def tieOf (dir : Bool) (y : ℤ) : ℤ := if dir then y+1 else y
def rearOf (dir : Bool) (y : ℤ) : ℤ := if dir then y+2 else y-1

theorem kin_walk (pos : 0 < k) : kinOf dir (k:ℤ) = ((Support.walk dir k 1:ℕ):ℤ) := by
  cases dir <;> simp only [kinOf,Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem tie_of (pos : 0 < k) : e.Tie (tieOf dir k) (z:ℝ) ↔ member j.A (Seventeen.baseAt j.A e.y k) z ∧
    member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z ∧ j.contact (Seventeen.baseAt j.A e.y k) dir z := by
  cases dir
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    simp only [tieOf,Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    push_cast
    rw [tie_iff]
    exact ⟨fun h => ⟨h.2.1,h.1,joint_back.mp h.2.2⟩,fun h => ⟨h.2.1,h.1,joint_back.mpr h.2.2⟩⟩
  simp only [tieOf,Support.walk,ite_true]
  rw [tie_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,joint_contact.mp h.2.2⟩,fun h => ⟨h.1,h.2.1,joint_contact.mpr h.2.2⟩⟩

theorem rear_of (pos : 1 < k) (h : e.Tie (rearOf dir k) (z:ℝ)) :
    j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) dir z := by
  cases dir
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    simp only [rearOf,Bool.false_eq_true,ite_false] at h
    rw [show ((n+2:ℕ):ℤ)-1 = (n:ℤ)+1 by push_cast; ring,tie_iff] at h
    exact joint_back.mp h.2.2
  simp only [rearOf,ite_true] at h
  rw [show ((k:ℕ):ℤ)+2 = ((k+1:ℕ):ℤ)+1 by push_cast; ring,tie_iff] at h
  exact joint_contact.mp h.2.2

/-- Is the donor in direction dir a band pitch? -/
def inner (r : Rims j.s) (dir : Bool) (y : ℤ) : Prop := if dir then y+1 < r.R else (r.L:ℤ) < y

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (Td : T ≤ dusk55 j v)
  (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big lane seen Td gd loyal gs ET

/-- The gift behind a birth of the band after s. -/
theorem Urgent.gift_at {y : ℤ} {x : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xE : x ≤ E)
    (h : e.Born dir y x) : ∃ (k : ℕ) (u x' : Time), y = k ∧ x = x' ∧ r.L ≤ k ∧ k < r.R ∧ s < x' ∧ x' ≤ E ∧
      dawn j v ≤ u ∧ e.Gift v T k (Support.walk dir k 1) dir u x' := by
  have ll := lane.l
  have hh := lane.h
  obtain ⟨k,u,x',rfl,rfl,h⟩ := h
  have sx' : s < x' := by exact_mod_cast sx
  have xE' : x' ≤ E := by exact_mod_cast xE
  have on' : Support.walk dir k 1 < j.s.Q := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have gx := gs.trans sx'.le
  refine ⟨k,u,x',rfl,rfl,by omega,by omega,sx',xE',?_,q.gift f init big lane seen Td gd
    (fun k t w a b c d => loyal k t w a b c d) (by omega) on' (step_beside (by omega)) gx
    (xE'.trans (le_self_add.trans ET)) h⟩
  have : g+j.s.high ≤ u+j.s.high := by
    exact (le_trans (le_of_eq (by ring)) (stride (show (1:Time) ≤ 133 by norm_num) g)).trans (gx.trans h.short.le)
  exact le_self_add.trans (gd.trans (le_of_add_le_add_right this))

omit lends in
/-- Load facts. -/
theorem Urgent.rise_at {y : ℤ} {x z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xz : x ≤ z) (zE : z ≤ E)
    (h : e.Born dir y x) (stay : ∀ u, x ≤ u → u ≤ z → e.Mem y u) : e.Heft y z = e.Heft (kinOf dir y) x+1 := by
  have ll := lane.l
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,G⟩ := q.gift_at f init big lane seen Td gd loyal gs ET Ly yR sx (xz.trans zE) h
  obtain ⟨z,rfl⟩ := real_date xz
  have xz' : x ≤ z := by exact_mod_cast xz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ed := (le_self_add.trans ET).trans Td
  rw [kin_walk (by omega),heft_eq,heft_eq]
  have h₁ := G.rises z xz' (zE'.trans ed) (fun y hy => mem_iff.mp (stay y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)))
  have h₂ := G.keeps x G.first.le (xE.trans ed) (fun y hy => G.stands y hy.1 (hy.2.trans le_self_add)
    ((hy.2.trans xE).trans (le_self_add.trans ET)))
  exact h₁.trans (congrArg (·+1) h₂.symm)

omit lends in
theorem Urgent.hold_at {y : ℤ} {x z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xz : x ≤ z) (zE : z ≤ E)
    (h : e.Born dir y x) (stay : ∀ u, x ≤ u → u ≤ z → e.Mem (kinOf dir y) u) :
    e.Heft (kinOf dir y) z = e.Heft (kinOf dir y) x := by
  have ll := lane.l
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,G⟩ := q.gift_at f init big lane seen Td gd loyal gs ET Ly yR sx (xz.trans zE) h
  obtain ⟨z,rfl⟩ := real_date xz
  have xz' : x ≤ z := by exact_mod_cast xz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ed := (le_self_add.trans ET).trans Td
  rw [kin_walk (by omega)] at stay ⊢
  rw [heft_eq,heft_eq]
  have early : ∀ y ∈ Set.Icc u x, member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y :=
    fun y hy => G.stands y hy.1 (hy.2.trans le_self_add) ((hy.2.trans xE).trans (le_self_add.trans ET))
  have h₁ := G.keeps z (G.first.le.trans xz') (zE'.trans ed) (fun y hy => by
    rcases le_total y x with g|g
    · exact early y ⟨hy.1,g⟩
    exact mem_iff.mp (stay y (by exact_mod_cast g) (by exact_mod_cast hy.2)))
  exact h₁.trans (G.keeps x G.first.le (xE.trans ed) early).symm

omit lends in
/-- The donor stands for 30 dwells after the birth, linked to its child. -/
theorem Urgent.firm_at {y : ℤ} {x : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xE : x+30*j.s.high ≤ E)
    (h : e.Born dir y x) : e.Tie (tieOf dir y) x ∧
      ∃ u < x, ∀ z, u ≤ z → z ≤ x+30*j.s.high → e.Mem (kinOf dir y) z := by
  have ll := lane.l
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,x,eq,rfl,kl,kr,sx',xE',du,G⟩ := q.gift_at f init big lane seen Td gd loyal gs ET Ly yR sx (by linarith) h
  have fin : x+30*j.s.high ≤ T := le_trans (by exact_mod_cast xE) (le_self_add.trans ET)
  obtain ⟨k',u',x',eq',ex,h⟩ := h
  subst eq
  obtain rfl : k = k' := by exact_mod_cast eq'
  obtain rfl : x = x' := by exact_mod_cast ex
  refine ⟨(tie_of (by omega)).mpr ⟨h.held x ⟨le_rfl,le_rfl⟩,G.stands x G.first.le le_self_add
    (le_self_add.trans fin),G.meet⟩,u,by exact_mod_cast G.first,fun z uz zx => ?_⟩
  obtain ⟨z,rfl⟩ := real_date uz
  rw [kin_walk (by omega)]
  have zx' : z ≤ x+30*j.s.high := by exact_mod_cast zx
  exact mem_iff.mpr (G.stands z (by exact_mod_cast uz) zx' (zx'.trans fin))

omit lends in
/-- The loaded donor of a lost child is marked at every later date and does not outlive the loss by 267 dwells. -/
theorem Urgent.fate_at {y : ℤ} {x w z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x)
    (long : x+3*j.s.high ≤ w) (wz : w ≤ z) (zE : z ≤ E) (h : e.Born dir y x)
    (mate : ∀ u, x ≤ u → u ≤ z → e.Mem (kinOf dir y) u)
    (links : ∀ u, x ≤ u → u < w → (inner r dir y → e.Tie (rearOf dir y) u) ∧ e.Tie (tieOf dir y) u)
    (loads : ∀ u, x ≤ u → u < w → 0 < e.Heft (kinOf dir y) u ∧ e.Heft (kinOf dir y) u < e.Heft y u)
    (gone : ∀ u, w ≤ u → u ≤ z → ¬e.Tie (tieOf dir y) u) :
    (∀ (k : ℕ) (z' : Time), y = k → z = z' →
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z')).decaying = true) ∧
      z < w+267*j.s.high := by
  have ll := lane.l
  have hh := lane.h
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,G⟩ := q.gift_at f init big lane seen Td gd loyal gs ET Ly yR sx (by linarith) h
  obtain ⟨w,rfl⟩ := real_date (g:=x) (z:=w) (by linarith)
  obtain ⟨z,rfl⟩ := real_date wz
  have long' : x+3*j.s.high ≤ w := by exact_mod_cast long
  have wz' : w ≤ z := by exact_mod_cast wz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ed := (le_self_add.trans ET).trans Td
  have dx := du.trans G.first.le
  have wd := (wz'.trans zE').trans ed
  rw [kin_walk (by omega)] at mate loads
  have tie {y : Time} (h : y ∈ Set.Ico x w) := (tie_of (e:=e) (dir:=dir) (k:=k) (by omega)).mp
    (links y (by exact_mod_cast h.1) (by exact_mod_cast h.2)).2
  obtain ⟨hot,end'⟩ := q.forsaken f init big lane seen kl kr G du long' wz' (zE'.trans ed)
    (fun y hy => mem_iff.mp (mate y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)))
    (fun y hy => (tie hy).1) (fun y hy => by
      by_cases off : Support.walk dir k 1 < r.L ∨ r.R ≤ Support.walk dir k 1
      · exact q.rear_link f lane seen kl kr (dx.trans hy.1) (hy.2.le.trans wd) off
      refine rear_of (by omega) ((links y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).1 ?_)
      cases dir <;> simp only [inner,Support.walk,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega)
    (fun y hy => (tie hy).2.2) (fun y hy => by
      have := (loads y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).1
      rwa [heft_eq] at this) (fun y hy => by
      have := (loads y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).2
      rwa [heft_eq,heft_eq] at this)
    (fun y hy l => gone y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2) ((tie_of (by omega)).mpr
      ⟨l.1,mem_iff.mp (mate y (by exact_mod_cast (le_self_add.trans long').trans hy.1) (by exact_mod_cast hy.2)),l.2⟩))
  refine ⟨fun k' z' h₁ h₂ => ?_,by exact_mod_cast end'⟩
  obtain rfl : k = k' := by exact_mod_cast h₁
  obtain rfl : z = z' := by exact_mod_cast h₂
  exact hot

omit lends in
/-- And it does not give again. -/
theorem Urgent.barren_at {y : ℤ} {x w z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x)
    (long : x+3*j.s.high ≤ w) (wz : w < z) (zE : z ≤ E) (h : e.Born dir y x)
    (mate : ∀ u, x ≤ u → u ≤ z → e.Mem (kinOf dir y) u)
    (links : ∀ u, x ≤ u → u < w → (inner r dir y → e.Tie (rearOf dir y) u) ∧ e.Tie (tieOf dir y) u)
    (loads : ∀ u, x ≤ u → u < w → 0 < e.Heft (kinOf dir y) u ∧ e.Heft (kinOf dir y) u < e.Heft y u)
    (gone : ∀ u, w ≤ u → u < z → ¬e.Tie (tieOf dir y) u) : ¬e.Born dir y z := by
  intro h'
  have ll := lane.l
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,z,rfl,rfl,kl,kr,sz,-,du,G⟩ := q.gift_at f init big lane seen Td gd loyal gs ET Ly yR (by linarith) zE h'
  have uz : (u:ℝ) < z := by exact_mod_cast G.first
  have zu : (z:ℝ) < u+j.s.high := by exact_mod_cast G.back
  have wu : w ≤ u := by
    by_contra! early
    have := ((tie_of (e:=e) (dir:=dir) (k:=k) (by omega)).mp (links u (by linarith) early).2).1
    exact G.empty u le_rfl G.first this
  have hot := (q.fate_at f init big lane seen Td gd loyal gs ET Ly yR sx long wu (by linarith) h
    (fun y a b => mate y a (by linarith)) links loads (fun y a b => gone y a (by linarith))).1 k u rfl rfl
  exact Bool.noConfusion (G.free.symm.trans hot)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.barren_at
