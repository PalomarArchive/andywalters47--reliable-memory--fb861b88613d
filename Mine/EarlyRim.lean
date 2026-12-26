module

public import Mine.EarlySide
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

/-! §17.2. The outer columns of a frame: no pull is paid in the first 84 dwells, for 76 dwells each end stays
within the old row's bound, every switch moves the axis by 0 or 2, and the drift over 100 dwells is small. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {l r m : ℕ} {a u b s t X E T : Time}

namespace Frame

theorem rim_le (f : Frame j y l r a X E T) (on : onRim l r m) : l ≤ m ∧ m ≤ r := by
  have := f.wide
  unfold onRim at on
  omega

theorem startX (f : Frame j y l r a X E T) : a ≤ X := le_self_add.trans f.warm

theorem endX (f : Frame j y l r a X E T) (h : X ≤ T) : X ∈ Set.Icc a T := ⟨f.startX,h⟩

/-- The states read and written by a call after X on an outer column. -/
theorem call_states (f : Frame j y l r a X E T) (on : onRim l r m)
    (c : Call j (baseAt j.A y m) u b) (Xb : X < b) (bT : b ≤ T) :
    (j.data (baseAt j.A y m) u).kind = .member ∧ (j.data (baseAt j.A y m) b).kind = .member ∧
      (j.data (baseAt j.A y m) u).repair.age.on+4*j.s.Q < j.s.U ∧
      (j.data (baseAt j.A y m) b).repair.age.on+4*j.s.Q < j.s.U := by
  have ab := f.startX.trans_lt Xb
  obtain ⟨m₀,m₁⟩ := c.member (f.rim m on) ab bT
  refine ⟨m₀,m₁,?_,f.top m on b ⟨ab.le,bT⟩⟩
  obtain ⟨w,aw,_,wb,e⟩ := c.held ab
  have := f.top m on w ⟨aw,wb.le.trans bT⟩
  change (j.data _ w).repair.age.on+_ < _ at this
  unfold data at *
  rwa [e] at this

/-- E1. No pull of an outer column is paid in the first 84 dwells after the old row. -/
theorem no_early_pull (f : Frame j y l r a X E T) (on : onRim l r m)
    (c : Call j (baseAt j.A y m) u b) (Xb : X < b) (bT : b ≤ T)
    (paid : Control.permitted (j.inputAt (baseAt j.A y m) u)) : X+84*j.s.high ≤ b := by
  obtain ⟨m₀,_,_,_⟩ := f.call_states on c Xb bT
  have full := LipCount.permitted_full m₀ paid
  change (j.data (baseAt j.A y m) u).syncWait.val = 128 at full
  obtain ⟨w,Xw,_,wb,e⟩ := c.held Xb
  have full' : (j.data (baseAt j.A y m) w).syncWait.val = 128 := by unfold data at *; rwa [e]
  have hX := f.endX (Xb.le.trans bT)
  have run := f.rim m on
  have cold : (j.data (baseAt j.A y m) X).syncWait.val = 0 :=
    cold_sync (run.until hX.1 hX.2) f.warm (f.old X ⟨hX.1,le_rfl⟩ m (f.rim_le on).1 (f.rim_le on).2).2.2
  obtain ⟨n,cost,low⟩ := meter_paid (Side.sub m run hX.1 Xw (wb.le.trans bT)) cold
  have big : (128:Time) ≤ n := by exact_mod_cast full'.symm.trans_le low
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have q := mul_le_mul_of_nonneg_right big (zero_le : 0 ≤ j.M.P.lower)
  have pos := j.M.P.pos
  change X+84*j.M.P.upper ≤ b
  rw [←NNReal.coe_lt_coe] at pos wb
  rw [←NNReal.coe_le_coe] at h q cost ⊢
  push_cast at pos wb h q cost ⊢
  linarith

/-- E3, one switch. The stored age stays, steps up on a spent countdown, or is pulled by a paid unit. -/
theorem rim_move (f : Frame j y l r a X E T) (on : onRim l r m)
    (c : Call j (baseAt j.A y m) u b) (Xb : X < b) (bT : b ≤ T) :
    let i := j.inputAt (baseAt j.A y m) u
    let x := j.data (baseAt j.A y m) u
    let z := j.data (baseAt j.A y m) b
    z.repair.age.on = x.repair.age.on ∨
    (z.repair.age.on = x.repair.age.on+1 ∧ x.repair.frozen.val = 0 ∧ x.marchWait.val = 1 ∧
      z.marchWait.val = 132) ∨
    ((z.repair.age.on:ℤ) = x.repair.age.on+sign x.raise ∧ x.repair.frozen.val ≠ 0 ∧
      Control.permitted i ∧ Seventeen.moves (Control.pulseRead i) x.depth ∧ X+84*j.s.high ≤ b) := by
  obtain ⟨m₀,m₁,t₀,t₁⟩ := f.call_states on c Xb bT
  dsimp only
  cases LipCount.turned c.act m₀ m₁ with
  | stay h =>
    have := LipCount.val_shift h t₀ t₁ (by norm_num) (by norm_num)
    change ((j.data _ b).repair.age.on:ℤ) = (j.data _ u).repair.age.on+0 at this
    exact .inl (by omega)
  | rise h bare due full =>
    have := LipCount.val_shift h t₀ t₁ (by norm_num) (by norm_num)
    change ((j.data _ b).repair.age.on:ℤ) = (j.data _ u).repair.age.on+1 at this
    exact .inr (.inl ⟨by omega,bare,due,full⟩)
  | pull h mark paid go _ =>
    have sg : ∀ q : Bool, |sign q| = 1 := by intro q; cases q <;> simp [sign]
    have sz := abs_le.mp (sg (j.inputAt (baseAt j.A y m) u).center.2.raise).le
    have := LipCount.val_shift h t₀ t₁ (by linarith [sz.1]) (by linarith [sz.2])
    exact .inr (.inr ⟨this,mark,paid,go,f.no_early_pull on c Xb bT paid⟩)

theorem rim_axis (f : Frame j y l r a X E T) (on : onRim l r m) (ht : t ∈ Set.Icc a T) :
    axis (plate j y t m) = 2*(plate j y t m).age.on+|(m:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,f.seat m on t ht]

/-- E3, one switch, on the axis. -/
theorem axis_move (f : Frame j y l r a X E T) (on : onRim l r m)
    (c : Call j (baseAt j.A y m) u b) (Xb : X < b) (bT : b ≤ T) {w : Time} (Xw : X ≤ w)
    (uw : u ≤ w) (wb : w < b) :
    axis (plate j y b m) = axis (plate j y w m) ∨ axis (plate j y b m) = axis (plate j y w m)+2 ∨
      (axis (plate j y b m) = axis (plate j y w m)-2 ∧ X+84*j.s.high ≤ b) := by
  have aX := f.startX
  have e : (plate j y w m) = (j.data (baseAt j.A y m) u).repair.toCell := by
    change (j.data (baseAt j.A y m) w).repair.toCell = _
    unfold data
    rw [c.still w uw wb]
  have h₁ := f.rim_axis on ⟨aX.trans Xb.le,bT⟩
  have h₂ := f.rim_axis on ⟨aX.trans Xw,wb.le.trans bT⟩
  have ea : (plate j y w m).age.on = (j.data (baseAt j.A y m) u).repair.age.on :=
    congrArg (fun q => q.age.on) e
  have move := f.rim_move on c Xb bT
  dsimp only at move
  change (plate j y b m).age.on = _ ∨ ((plate j y b m).age.on = _ ∧ _) ∨
    (((plate j y b m).age.on:ℤ) = _ ∧ _) at move
  rw [h₁,h₂,ea]
  rcases move with h|h|h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  obtain ⟨h,_,_,_,late⟩ := h
  generalize (j.data (baseAt j.A y m) u).raise = q at h
  cases q
  · exact .inr (.inr ⟨by simp only [sign,Bool.false_eq_true,ite_false] at h; omega,late⟩)
  exact .inr (.inl (by simp only [sign,ite_true] at h; omega))

/-- E3. Over 100 dwells an outer column drifts by at most 302. -/
theorem drift (f : Frame j y l r a X E T) (on : onRim l r m) (as : a ≤ s) (st : s ≤ t) (tT : t ≤ T)
    (short : t ≤ s+100*j.s.high) : |axis (plate j y t m)-axis (plate j y s m)| ≤ 302 := by
  obtain ⟨n,cost,h⟩ := slow_age (Side.sub m (f.rim m on) as st tT)
    (fun w hw => f.top m on w ⟨as.trans hw.1,hw.2.trans tT⟩)
  have := few (c:=100) cost (by exact_mod_cast short)
  change |((plate j y t m).age.on:ℤ)-(plate j y s m).age.on| ≤ n at h
  rw [f.rim_axis on ⟨as.trans st,tT⟩,f.rim_axis on ⟨as,st.trans tT⟩]
  rw [abs_le] at h ⊢
  omega

/-- Two columns of the old row have lifts no further apart than their pitches. -/
theorem span (f : Frame j y l r a X E T) (ht : t ∈ Set.Icc a X) (k : ℕ) : ∀ m, l ≤ m → m+k ≤ r →
    Far (k:ℤ) (plate j y t m) (plate j y t (m+k)) := by
  induction k with
  | zero => intro m _ _; exact Far.refl
  | succ k ih =>
    intro m lm mr
    have link := f.linked t ht (m+k) (by omega) (by omega)
    have match' := j.open_match (f.old t ht (m+k) (by omega) (by omega)).1
      (f.old t ht (m+k+1) (by omega) (by omega)).1 link
    have one : Far 1 (plate j y t (m+k)) (plate j y t (m+k+1)) := close_of_link match' link
    have := (ih m lm (by omega)).trans one
    push_cast
    exact this

theorem side_left (f : Frame j y l r a X E T) (XT : X ≤ T) :
    Side j y true l (l+1) (l+2) r ((r:ℤ)-l) a X T := by
  have w := f.wide
  have sh := f.short
  have onl : onRim l r l := .inl rfl
  have onm : onRim l r (l+1) := .inr (.inl rfl)
  have onr : onRim l r r := .inr (.inr (.inr rfl))
  refine ⟨f.rim _ onl,f.rim _ onm,f.rim _ onr,f.top _ onl,f.top _ onm,f.top _ onr,f.seat _ onl,
    f.seat _ onm,f.seat _ onr,fun t ht => (f.old t ht l (by omega) (by omega)).2.2,
    fun t ht => (f.old t ht (l+1) (by omega) (by omega)).2.2,
    fun t ht => (f.old t ht r (by omega) (by omega)).2.2,forward_site _ _ _,forward_site _ _ _,
    f.pairL,fun t ht => f.linked t ht (l+1) (by omega) (by omega),
    fun t ht => (f.old t ht (l+2) (by omega) (by omega)).1,fun t ht => ?_,fun t ht => ?_,
    .inl (by ring),by omega,f.warm,XT⟩
  · have := f.span ht (r-(l+1)) (l+1) (by omega) (by omega)
    rwa [show l+1+(r-(l+1)) = r by omega,show ((r-(l+1):ℕ):ℤ) = (r:ℤ)-l-1 by omega] at this
  have := f.span ht (r-(l+2)) (l+2) (by omega) (by omega)
  rwa [show l+2+(r-(l+2)) = r by omega,show ((r-(l+2):ℕ):ℤ) = (r:ℤ)-l-2 by omega] at this

theorem side_right (f : Frame j y l r a X E T) (XT : X ≤ T) :
    Side j y false r (r-1) (r-2) l ((r:ℤ)-l) a X T := by
  have w := f.wide
  have sh := f.short
  have onl : onRim l r l := .inl rfl
  have onm : onRim l r (r-1) := .inr (.inr (.inl (by omega)))
  have onr : onRim l r r := .inr (.inr (.inr rfl))
  have back (t : Time) (m : ℕ) (pos : 0 < m) (h : joint j.A y t (m-1)) :
      siblings (plate j y t m) (plate j y t (m-1)) false := by
    have := Thirteen.swap _ _ true h
    change siblings (plate j y t (m-1+1)) _ _ at this
    rwa [Nat.sub_add_cancel pos] at this
  have near₀ (m : ℕ) (pos : 0 < m) :
      Gap15.near j.A (baseAt j.A y m) false = baseAt j.A y (m-1) := by
    have := prior_site j.A y (m-1)
    rwa [Nat.sub_add_cancel pos] at this
  refine ⟨f.rim _ onr,f.rim _ onm,f.rim _ onl,f.top _ onr,f.top _ onm,f.top _ onl,f.seat _ onr,
    f.seat _ onm,f.seat _ onl,fun t ht => (f.old t ht r (by omega) (by omega)).2.2,
    fun t ht => (f.old t ht (r-1) (by omega) (by omega)).2.2,
    fun t ht => (f.old t ht l (by omega) (by omega)).2.2,near₀ r (by omega),near₀ (r-1) (by omega),
    fun t ht => back t r (by omega) (f.pairR t ht),
    fun t ht => back t (r-1) (by omega) (f.linked t ht (r-1-1) (by omega) (by omega)),
    fun t ht => (f.old t ht (r-2) (by omega) (by omega)).1,fun t ht => ?_,fun t ht => ?_,
    .inr (by ring),by omega,f.warm,XT⟩
  · have := (f.span ht (r-1-l) l (by omega) (by omega)).symm
    rwa [show l+(r-1-l) = r-1 by omega,show ((r-1-l:ℕ):ℤ) = (r:ℤ)-l-1 by omega] at this
  have := (f.span ht (r-2-l) l (by omega) (by omega)).symm
  rwa [show l+(r-2-l) = r-2 by omega,show ((r-2-l:ℕ):ℤ) = (r:ℤ)-l-2 by omega] at this

/-- E2. For 76 dwells after the old row each end stays within the bound of that row. -/
theorem early_left (f : Frame j y l r a X E T) (Xt : X ≤ t) (tT : t ≤ T) (short : t ≤ X+76*j.s.high) :
    axis (plate j y t l) ≤ axis (plate j y X r)+((r:ℤ)-l) :=
  (f.side_left (Xt.trans tT)).early Xt tT short

theorem early_right (f : Frame j y l r a X E T) (Xt : X ≤ t) (tT : t ≤ T) (short : t ≤ X+76*j.s.high) :
    axis (plate j y t r) ≤ axis (plate j y X l)+((r:ℤ)-l) :=
  (f.side_right (Xt.trans tT)).early Xt tT short

/-- The old row itself is within the bound. -/
theorem start (f : Frame j y l r a X E T) (XT : X ≤ T) :
    |axis (plate j y X l)-axis (plate j y X r)| ≤ (r:ℤ)-l := by
  have h := f.side_left XT
  have q := abs_sub_le (axis (plate j y X l)) (axis (plate j y X (l+1))) (axis (plate j y X r))
  linarith [h.pair h.inX,h.span]
end Frame
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Frame.no_early_pull
#print axioms Gacs.Paper.Frontier.Stage.Frame.rim_move
#print axioms Gacs.Paper.Frontier.Stage.Frame.axis_move
#print axioms Gacs.Paper.Frontier.Stage.Frame.drift
#print axioms Gacs.Paper.Frontier.Stage.Frame.early_left
#print axioms Gacs.Paper.Frontier.Stage.Frame.early_right
#print axioms Gacs.Paper.Frontier.Stage.Frame.start
#print axioms Gacs.Paper.Frontier.Stage.switch_call
