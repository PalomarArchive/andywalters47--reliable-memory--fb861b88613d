module

public import Mine.StartQuiet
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

/-! §17.2. An outer column of a frame that rises by march. Its neighbour was one ahead and deeply supported
less than five dwells before, and is not pulled back until the rise is done. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {l r : ℕ} {a b u σ z X E T : Time} {q : Bool}

/-- What the rise of the column m₀ at z, with neighbour m₁ toward q, leaves behind. -/
structure Launch (j : Stage p d) (y : ℤ) (q : Bool) (m₀ m₁ N : ℕ) (σ z T v : Time) : Prop where
  before : v < σ
  short : z < v+5*j.s.high
  deep : N < Seventeen.depthAt j.A (baseAt j.A y m₁) v q
  seen : axis (plate j y z m₀) ≤ axis (plate j y v m₁)+1
  dates : ∀ s ∈ Set.Icc v z, axis (plate j y z m₀) ≤ axis (plate j y s m₁)+1
  calls : ∀ τ e, Call j (baseAt j.A y m₁) τ e → v ≤ e → τ < z → e ≤ T →
    axis (plate j y z m₀) ≤ axis (plate j y e m₁)+1

theorem near_back {x x' : ℤ} (h : Gap15.near j.A x q = x') : Gap15.near j.A x' (!q) = x := by
  subst h
  cases q <;> simp [Gap15.near,Ten.shift]

namespace Side
variable {m₀ m₁ m₂ e N : ℕ} {n : ℤ}
variable (S : Side j y q m₀ m₁ m₂ e n a X T)
include S

/-- A second column ahead of an unmarked outer column stays ahead of it through one call. -/
theorem keep (c : Call j (baseAt j.A y m₁) u b) (au : a ≤ u) (bT : b ≤ T)
    (bare : (plate j y u m₀).frozen.val = 0)
    (above : axis (plate j y u m₀)+1 ≤ axis (plate j y u m₁)) :
    axis (plate j y u m₀)+1 ≤ axis (plate j y b m₁) := by
  have hu : u ∈ Set.Icc a T := ⟨au,c.lt.le.trans bT⟩
  have hb : b ∈ Set.Icc a T := ⟨au.trans c.lt.le,bT⟩
  have m := S.run₁.live u hu
  have now := S.run₁.live b hb
  have t₀ := S.top₁ u hu
  have t₁ := S.top₁ b hb
  have h₁ := S.high₁ hu
  have h₂ := S.high₁ hb
  cases LipCount.turned c.act m now with
  | stay h =>
    have := LipCount.val_shift h t₀ t₁ (by norm_num) (by norm_num)
    change ((plate j y b m₁).age.on:ℤ) = (plate j y u m₁).age.on+0 at this
    omega
  | rise h _ _ _ =>
    have := LipCount.val_shift h t₀ t₁ (by norm_num) (by norm_num)
    change ((plate j y b m₁).age.on:ℤ) = (plate j y u m₁).age.on+1 at this
    omega
  | pull h _ _ go _ =>
    have sees := LipCount.pull_sees go (!q)
    obtain ⟨adj,_,_,mark⟩ := sees
    have site : (Control.cells (j.inputAt (baseAt j.A y m₁) u)).side (!q) = plate j y u m₀ := by
      change ((j.inputAt (baseAt j.A y m₁) u).side (!q)).2.repair.toCell = _
      rw [side_at adj,near_back S.next₀]; rfl
    rw [site] at mark
    change jump (j.data (baseAt j.A y m₁) u).raise (plate j y u m₁) (plate j y u m₀) ≤ 1 → _ at mark
    generalize hk : (j.inputAt (baseAt j.A y m₁) u).center.2.raise = k at h
    have hk' : (j.data (baseAt j.A y m₁) u).raise = k := hk
    rw [hk'] at mark
    cases k with
    | true =>
      have := LipCount.val_shift h t₀ t₁ (by simp [sign]) (by simp [sign])
      change ((plate j y b m₁).age.on:ℤ) = (plate j y u m₁).age.on+1 at this
      omega
    | false =>
      exfalso
      have pr := abs_le.mp (S.pair hu)
      have M := j.open_match (S.run₀.live u hu) m (S.link₀ u hu)
      have nb := neighbours M
      change centerDist (plate j y u m₀) = centerDist (plate j y u m₁)+1 ∨
        centerDist (plate j y u m₁) = centerDist (plate j y u m₀)+1 at nb
      have big : 210 ≤ j.s.Q ∧ 4*j.s.Q ≤ j.s.U := ⟨(stages j.s).1,le_add_self⟩
      have e₀ : axis (plate j y u m₀) = 2*(plate j y u m₀).age.on+centerDist (plate j y u m₀) := rfl
      have e₁ : axis (plate j y u m₁) = 2*(plate j y u m₁).age.on+centerDist (plate j y u m₁) := rfl
      have lo : -(j.s.U:ℤ) < 2*(((plate j y u m₀).age.on:ℤ)-(plate j y u m₁).age.on) := by omega
      have hi : 2*(((plate j y u m₀).age.on:ℤ)-(plate j y u m₁).age.on) ≤ (j.s.U:ℤ) := by omega
      have eq := jump_liftOn (k:=false) (lift_self (plate j y u m₁)) (lift_self (plate j y u m₀)) lo hi
      have small : jump false (plate j y u m₁) (plate j y u m₀) ≤ 1 := by
        rw [eq]
        change -(axis (plate j y u m₀)) - -(axis (plate j y u m₁)) ≤ 1
        linarith [pr.1]
      exact (mark small).1 bare

/-- The rise of the outer column. -/
theorem launch (c : Call j (baseAt j.A y m₀) σ z) (late : a+8*j.s.high ≤ z) (zT : z ≤ T)
    (up : (plate j y z m₀).age.on = (plate j y σ m₀).age.on+1)
    (bare : (plate j y σ m₀).frozen.val = 0) (small : N+2 ≤ 43)
    (room : ((N+2:ℕ):ℤ) ≤ Control.roomAt j.s m₀ q) :
    ∃ v, Launch j y q m₀ m₁ N σ z T v := by
  have H : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have near : z < σ+j.s.high := c.near
  have σz := c.lt
  have aσ : a+7*j.s.high ≤ σ := by
    rw [←NNReal.coe_le_coe] at late ⊢; rw [←NNReal.coe_lt_coe] at near
    push_cast at *; linarith
  have hσ : σ ∈ Set.Icc a T := ⟨le_self_add.trans aσ,σz.le.trans zT⟩
  have hz : z ∈ Set.Icc a T := ⟨hσ.1.trans σz.le,zT⟩
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have mσ := S.run₀.live σ hσ
  have mz := S.run₀.live z hz
  have due : (j.data (baseAt j.A y m₀) σ).marchWait.val = 1 := by
    cases LipCount.turned c.act mσ mz with
    | stay h =>
      have := LipCount.val_shift h (S.top₀ σ hσ) (S.top₀ z hz) (by norm_num) (by norm_num)
      change ((plate j y z m₀).age.on:ℤ) = (plate j y σ m₀).age.on+0 at this
      omega
    | rise _ _ due _ => exact due
    | pull _ mark => exact (mark bare).elim
  have run := S.run₀.until hσ.1 hσ.2
  have young : ∀ w ∈ Set.Icc a σ, (j.A.F (j.h (baseAt j.A y m₀) w)).age.on < j.s.U-1 := by
    intro w hw
    have := S.top₀ w ⟨hw.1,hw.2.trans hσ.2⟩
    change (plate j y w m₀).age.on < _
    omega
  have calm (w : Time) (aw : a ≤ w) (wz : w < z) (short : z ≤ w+30*j.s.high) :
      (plate j y w m₀).frozen.val = 0 ∧ (plate j y w m₀).age.on = (plate j y σ m₀).age.on ∧
        (j.data (baseAt j.A y m₀) w).marchWait.val ≤ 61 := by
    rcases le_total σ w with g|g
    · have e : j.data (baseAt j.A y m₀) w = j.data (baseAt j.A y m₀) σ := by
        unfold data; rw [c.still w g wz]
      change (j.data (baseAt j.A y m₀) w).repair.frozen.val = 0 ∧
        (j.data (baseAt j.A y m₀) w).repair.age.on = _ ∧ _
      rw [e]
      exact ⟨bare,rfl,by omega⟩
    exact quiet run bare due ⟨aw,g⟩ (σz.le.trans short)
  obtain ⟨v₁,av₁,v₁σ,back₁,made₁⟩ := run.latest (by
    change a+2*j.s.high ≤ σ
    rw [←NNReal.coe_le_coe] at aσ ⊢; push_cast at *; linarith [j.s.high.coe_nonneg])
  change σ < v₁+2*j.s.high at back₁
  have far₁ : a+5*j.s.high ≤ v₁ := by
    rw [←NNReal.coe_le_coe] at aσ ⊢; rw [←NNReal.coe_lt_coe] at back₁; push_cast at *; linarith
  obtain ⟨v,av,vv₁,back₂,made⟩ := (run.until av₁ v₁σ.le).latest (by
    change a+2*j.s.high ≤ v₁
    rw [←NNReal.coe_le_coe] at far₁ ⊢; push_cast at *; linarith [j.s.high.coe_nonneg])
  change v₁ < v+2*j.s.high at back₂
  have far : a+3*j.s.high ≤ v := by
    rw [←NNReal.coe_le_coe] at far₁ ⊢; rw [←NNReal.coe_lt_coe] at back₂; push_cast at *; linarith
  have total : z < v+5*j.s.high := by
    rw [←NNReal.coe_lt_coe] at near back₁ back₂ ⊢; push_cast at *; linarith
  have vσ := vv₁.trans v₁σ
  have hv : v ∈ Set.Icc a T := ⟨av,vσ.le.trans hσ.2⟩
  have hv₁ : v₁ ∈ Set.Icc a T := ⟨av₁,v₁σ.le.trans hσ.2⟩
  have window (w : Time) (h : v ≤ w+j.s.high) : z ≤ w+30*j.s.high := by
    rw [←NNReal.coe_le_coe] at h ⊢; rw [←NNReal.coe_lt_coe] at total H; push_cast at *; linarith
  have old (w : Time) (h : v ≤ w+j.s.high) : a ≤ w := by
    rw [←NNReal.coe_le_coe] at h far ⊢; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
  have q₁ := calm v₁ av₁ (v₁σ.trans σz) (window v₁ (vv₁.le.trans le_self_add))
  have mv := S.run₀.live v hv
  have mv₁ := S.run₀.live v₁ hv₁
  have deep₁ := full_input (q:=q) made₁ mv₁ mσ bare (q₁.2.2.trans (by norm_num)) small (by
    change _ ≤ Control.roomAt j.s (plate j y v₁ m₀).addr.val q
    rw [S.seat₀ v₁ hv₁]; exact room)
  have deep := deep_read (n:=N) made mv₁ deep₁
  rw [S.next₀] at deep
  have go := LipCount.low_free (j.physical (atTime j.h v) (baseAt j.A y m₀) _ made) mv mv₁
    (q₁.2.2.trans (by norm_num))
  have lead := S.lead hv go
  have flat (w : Time) (aw : a ≤ w) (wz : w < z) (short : z ≤ w+30*j.s.high) :
      axis (plate j y w m₀) = axis (plate j y σ m₀) := by
    rw [S.high₀ ⟨aw,wz.le.trans zT⟩,S.high₀ hσ,(calm w aw wz short).2.1]
  have risen : axis (plate j y z m₀) = axis (plate j y σ m₀)+2 := by
    rw [S.high₀ hz,S.high₀ hσ,up]; push_cast; ring
  have one {τ b : Time} (k : Call j (baseAt j.A y m₁) τ b) (vb : v ≤ b) (τz : τ < z) (bT : b ≤ T)
      (above : axis (plate j y σ m₀)+1 ≤ axis (plate j y τ m₁)) :
      axis (plate j y σ m₀)+1 ≤ axis (plate j y b m₁) := by
    have w : v ≤ τ+j.s.high := vb.trans k.near.le
    have f := flat τ (old τ w) τz (window τ w)
    rw [←f] at above ⊢
    exact S.keep k (old τ w) bT (calm τ (old τ w) τz (window τ w)).1 above
  have dates (s : Time) (hs : s ∈ Set.Icc v z) :
      axis (plate j y σ m₀)+1 ≤ axis (plate j y s m₁) := by
    have run₁ := sub m₁ S.run₁ av hs.1 (hs.2.trans zT)
    by_contra no
    have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
    obtain ⟨b,vb,bs,sw,bad,before⟩ := firstExit reg.right reg.finite (x:=baseAt j.A y m₁) (a:=v) (t:=s)
      (P:=fun w => axis (j.A.F w).toCell ≥ axis (plate j y σ m₀)+1) hs.1
      (by change _ ≤ axis (plate j y v m₁); rw [lead,flat v av (vσ.trans σz) (window v le_self_add)]) no
    obtain ⟨τ,k,_,_,_⟩ := switch_call run₁ vb bs sw
    refine bad (one k vb.le (k.lt.trans_le (bs.trans hs.2)) (bs.trans (hs.2.trans zT)) ?_)
    have h := before (max v τ) (le_max_left _ _) (max_lt vb k.lt)
    have e := k.still (max v τ) (le_max_right _ _) (max_lt vb k.lt)
    change _ ≤ axis (j.A.F (j.h (baseAt j.A y m₁) τ)).toCell
    rw [←e]; exact h
  refine ⟨v,vσ,total,deep,?_,fun s hs => ?_,fun τ e k ve τz eT => ?_⟩
  · have := dates v ⟨le_rfl,(vσ.trans σz).le⟩
    linarith
  · have := dates s hs
    linarith
  suffices axis (plate j y σ m₀)+1 ≤ axis (plate j y e m₁) by linarith
  rcases le_or_gt e z with ez|ze
  · exact dates e ⟨ve,ez⟩
  refine one k ve τz eT ?_
  have h := dates z ⟨(vσ.trans σz).le,le_rfl⟩
  have e := k.still z τz.le ze
  change _ ≤ axis (j.data (baseAt j.A y m₁) τ).repair.toCell
  change _ ≤ axis (j.data (baseAt j.A y m₁) z).repair.toCell at h
  unfold data at *
  rwa [e] at h
end Side

namespace Frame
theorem late_start (f : Frame j y l r a X E T) (late : X+8*j.s.high ≤ z) : a+8*j.s.high ≤ z := by
  have := f.startX
  rw [←NNReal.coe_le_coe] at this late ⊢
  push_cast at *
  linarith [j.s.high.coe_nonneg]

/-- (M1)–(M4) on the left. -/
theorem launch_left (f : Frame j y l r a X E T) (c : Call j (baseAt j.A y l) σ z)
    (late : X+8*j.s.high ≤ z) (zT : z ≤ T)
    (up : (plate j y z l).age.on = (plate j y σ l).age.on+1)
    (bare : (plate j y σ l).frozen.val = 0) :
    ∃ v, Launch j y true l (l+1) (r-l-1) σ z T v := by
  have h₁ := f.wide
  have h₂ := f.short
  have h₃ := f.right
  refine (f.side_left ((le_self_add.trans late).trans zT)).launch c (f.late_start late) zT up bare
    (by omega) ?_
  simp only [Control.roomAt,ite_true]
  omega

/-- (M1)–(M4) on the right. -/
theorem launch_right (f : Frame j y l r a X E T) (c : Call j (baseAt j.A y r) σ z)
    (late : X+8*j.s.high ≤ z) (zT : z ≤ T)
    (up : (plate j y z r).age.on = (plate j y σ r).age.on+1)
    (bare : (plate j y σ r).frozen.val = 0) :
    ∃ v, Launch j y false r (r-1) (r-l-1) σ z T v := by
  have h₁ := f.wide
  have h₂ := f.short
  refine (f.side_right ((le_self_add.trans late).trans zT)).launch c (f.late_start late) zT up bare
    (by omega) ?_
  simp only [Control.roomAt,Bool.false_eq_true,ite_false]
  omega
end Frame
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Frame.launch_left
#print axioms Gacs.Paper.Frontier.Stage.Frame.launch_right
