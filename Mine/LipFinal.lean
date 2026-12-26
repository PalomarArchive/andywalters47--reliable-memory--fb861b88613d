module

public import Mine.LipBound
public import Mine.LipTurn
public import Mine.StartRise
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

/-! §17.2. The clocks of the two outermost columns of a frame. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {l r m n : ℕ} {a u b s t z X E T : Time} {k : Bool}

theorem Call.seen {x : ℤ} (c : Call j x u b) : Seen j x b u b :=
  ⟨c,le_rfl,rfl,fun w h h' => by rw [le_antisymm h' h],
    c.near.trans_le (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) u)⟩

namespace Frame

/-- The last step of an outer column is a march upwards or a paid pull. -/
theorem last_kind (f : Frame j y l r a X E T) (on : onRim l r m) (S : LastStep j y m X t k u z) (tT : t ≤ T) :
    (k = true ∧ (plate j y z m).age.on = (plate j y u m).age.on+1 ∧ (plate j y u m).frozen.val = 0) ∨
    (X+84*j.s.high ≤ z ∧ (plate j y u m).frozen.val ≠ 0 ∧
      Control.permitted (j.inputAt (baseAt j.A y m) u) ∧ (j.data (baseAt j.A y m) u).raise = k) := by
  have aX := f.startX
  have zT := S.le.trans tT
  have ub := S.call.lt
  have hw : max X u < z := max_lt S.after ub
  have step := S.step (max X u) (le_max_left _ _) (le_max_right _ _) hw
  have e : plate j y (max X u) m = plate j y u m := by
    change (j.data (baseAt j.A y m) (max X u)).repair.toCell = (j.data (baseAt j.A y m) u).repair.toCell
    unfold data
    rw [S.call.still _ (le_max_right _ _) hw]
  have h₁ := f.rim_axis on ⟨aX.trans S.after.le,zT⟩
  have h₂ := f.rim_axis on (t:=max X u) ⟨aX.trans (le_max_left _ _),hw.le.trans zT⟩
  rw [e] at h₂ step
  rw [h₁,h₂] at step
  have move := f.rim_move on S.call S.after zT
  dsimp only at move
  change (plate j y z m).age.on = (plate j y u m).age.on ∨
    ((plate j y z m).age.on = (plate j y u m).age.on+1 ∧ _) ∨
    (((plate j y z m).age.on:ℤ) = (plate j y u m).age.on+_ ∧ _) at move
  rcases move with h|⟨h,bare,_⟩|⟨h,mark,paid,_,late⟩
  · exfalso
    cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at step <;> omega
  · left
    refine ⟨?_,h,bare⟩
    cases k
    · exfalso; simp only [signed,Bool.false_eq_true,ite_false] at step; omega
    rfl
  right
  refine ⟨late,mark,paid,?_⟩
  generalize (j.data (baseAt j.A y m) u).raise = q at h
  cases q <;> cases k <;> simp only [sign,signed,Bool.false_eq_true,ite_false,ite_true] at step h ⊢ <;>
    omega

theorem big (h : funded j.s) : 100000 ≤ j.s.U := by
  have q := (stages j.s).1
  have e := h.fit.2.2
  have : shrinkAges*210 ≤ shrinkAges*j.s.Q := Nat.mul_le_mul_left _ q
  have : 100000 ≤ shrinkAges*210 := by decide
  omega

theorem last_pull (f : Frame j y l r a X E T) (on : onRim l r m) (c : Call j (baseAt j.A y m) u z)
    (zT : z ≤ T) (late : X+84*j.s.high ≤ z) (mark : (plate j y u m).frozen.val ≠ 0)
    (paid : Control.permitted (j.inputAt (baseAt j.A y m) u)) {q : Bool}
    (home : ∀ t ∈ Set.Icc a T, 0 < (j.data (baseAt j.A y m) t).syncWait.val →
      ¬points (plate j y t m).frozen (!q)) (sgn : (j.data (baseAt j.A y m) u).raise = k) :
    Pulled j (baseAt j.A y m) q k z u z := by
  have aX := f.startX
  have near := c.near
  have hu : u ∈ Set.Icc a T := by
    refine ⟨?_,c.lt.le.trans zT⟩
    change z < u+j.s.high at near
    rw [←NNReal.coe_lt_coe] at near
    rw [←NNReal.coe_le_coe] at late aX ⊢
    push_cast at late aX near ⊢
    linarith [j.s.high.coe_nonneg]
  have m₀ : (j.data (baseAt j.A y m) u).kind = .member := (f.rim m on).live u hu
  have full := LipCount.permitted_full m₀ paid
  have no := home u hu (by change (j.data (baseAt j.A y m) u).syncWait.val = 128 at full; omega)
  refine ⟨c.seen,paid.1,?_,sgn⟩
  change points (plate j y u m).frozen q
  cases q <;> simp only [points,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at no ⊢ <;>
    omega

theorem lane_left (f : Frame j y l (l+n) a X E T) :
    Lane j (fun i => baseAt j.A y (l+i)) (fun i => ((l+i:ℕ):ℤ)) n true a X E T := by
  have w := f.wide
  have sh := f.short
  have le := f.left
  have ri := f.right
  have on {i : ℕ} (h : laneRim n i) : onRim l (l+n) (l+i) := by unfold laneRim at h; unfold onRim; omega
  refine ⟨by omega,by omega,fun i _ => forward_site _ _ _,fun i _ => near_back (forward_site _ _ _),
    fun i h => ?_,fun i _ => ?_,f.warm,f.order,f.brief,fun i h => f.tests _ (by omega) (by omega),
    fun i h => (f.rim _ (on h)).live,fun i h => f.seat _ (on h),f.pairL,fun t ht => ?_⟩
  · constructor <;> push_cast <;> omega
  · simp only [sign,ite_true]; push_cast; ring
  have := f.pairR t ht
  unfold joint at this
  rw [show l+n-1+1 = l+n by omega,show l+n-1 = l+(n-1) by omega] at this
  exact this

theorem lane_right (f : Frame j y l (l+n) a X E T) :
    Lane j (fun i => baseAt j.A y (l+n-i)) (fun i => ((l+n-i:ℕ):ℤ)) n false a X E T := by
  have w := f.wide
  have sh := f.short
  have le := f.left
  have ri := f.right
  have on {i : ℕ} (h : laneRim n i) : onRim l (l+n) (l+n-i) := by unfold laneRim at h; unfold onRim; omega
  have fwd (i : ℕ) (h : i < n) :
      Gap15.near j.A (baseAt j.A y (l+n-(i+1))) true = baseAt j.A y (l+n-i) := by
    rw [forward_site,show l+n-(i+1)+1 = l+n-i by omega]
  refine ⟨by omega,by omega,fun i h => near_back (fwd i h),fun i h => fwd i h,
    fun i h => ?_,fun i h => ?_,f.warm,f.order,f.brief,fun i h => f.tests _ (by omega) (by omega),
    fun i h => (f.rim _ (on h)).live,fun i h => f.seat _ (on h),fun t ht => ?_,fun t ht => ?_⟩
  · constructor <;> omega
  · simp only [sign,Bool.false_eq_true,ite_false]; omega
  · have := swap _ _ _ (f.pairR t ht)
    rw [show l+n-1+1 = l+n by omega] at this
    exact this
  have := swap _ _ _ (f.pairL t ht)
  change siblings (Seventeen.row j.A y t (l+n-(n-1))) (Seventeen.row j.A y t (l+n-n)) false
  rw [show l+n-(n-1) = l+1 by omega,show l+n-n = l by omega]
  exact this

theorem ends_left (f : Frame j y l (l+n) a X E T) (fund : funded j.s) (Xt : X ≤ t) (tT : t ≤ T)
    (weak : ∀ s ∈ Set.Icc X t, |axis (plate j y s l)-axis (plate j y s (l+n))| ≤ 1000) :
    Ends j (fun i => baseAt j.A y (l+i)) (fun i => ((l+i:ℕ):ℤ)) n true a X E T t := by
  have w := f.wide
  have onl : onRim l (l+n) l := .inl rfl
  have onr : onRim l (l+n) (l+n) := .inr (.inr (.inr rfl))
  refine ⟨f.lane_left,big fund,Xt,tT,fun s u h h' h'' q => f.drift onl h h' h'' q,
    fun s hs => (f.side_left (Xt.trans tT)).pair hs,weak,fun s hs q => ?_,?_,?_⟩
  · have := f.early_left hs.1 (hs.2.trans tT) q
    push_cast at this
    change axis (plate j y s l) ≤ axis (plate j y X (l+n))+n
    omega
  · rcases f.last_step onl true Xt tT with h|⟨u,z,S⟩
    · exact .inl h
    right
    refine ⟨z,S.after,S.le,S.rest,fun late => ?_⟩
    rcases f.last_kind onl S tT with ⟨_,up,bare⟩|⟨far,mark,paid,sgn⟩
    · left
      obtain ⟨v,L⟩ := f.launch_left S.call late (S.le.trans tT) up bare
      refine ⟨v,L.before.trans S.call.lt,L.short,?_,L.seen,fun τ e c h h' h'' => L.calls τ e c h h' h''⟩
      have := L.deep
      change _ < ((j.data (baseAt j.A y (l+1)) v).depth true).val at this
      change n < ((j.data (baseAt j.A y (l+1)) v).depth true).val+1+1
      omega
    exact .inr ⟨far,u,z,f.last_pull onl S.call (S.le.trans tT) far mark paid f.homeL sgn⟩
  rcases f.last_step onr false Xt tT with h|⟨u,z,S⟩
  · left
    intro s hs
    have := h s hs
    simp only [signed,Bool.false_eq_true,ite_false] at this
    exact neg_le_neg_iff.mp this
  right
  rcases f.last_kind onr S tT with ⟨no,_⟩|⟨far,mark,paid,sgn⟩
  · cases no
  refine ⟨z,far,S.le,fun s hs => ?_,u,z,f.last_pull (q:=false) onr S.call (S.le.trans tT) far mark paid f.homeR sgn⟩
  have := S.rest s hs
  simp only [signed,Bool.false_eq_true,ite_false] at this
  exact neg_le_neg_iff.mp this

theorem ends_right (f : Frame j y l (l+n) a X E T) (fund : funded j.s) (Xt : X ≤ t) (tT : t ≤ T)
    (weak : ∀ s ∈ Set.Icc X t, |axis (plate j y s l)-axis (plate j y s (l+n))| ≤ 1000) :
    Ends j (fun i => baseAt j.A y (l+n-i)) (fun i => ((l+n-i:ℕ):ℤ)) n false a X E T t := by
  have w := f.wide
  have onl : onRim l (l+n) l := .inl rfl
  have onr : onRim l (l+n) (l+n) := .inr (.inr (.inr rfl))
  have e : l+n-n = l := by omega
  refine ⟨f.lane_right,big fund,Xt,tT,fun s u h h' h'' q => f.drift onr h h' h'' q,
    fun s hs => (f.side_right (Xt.trans tT)).pair hs,fun s hs => ?_,fun s hs q => ?_,?_,?_⟩
  · change |axis (plate j y s (l+n))-axis (plate j y s (l+n-n))| ≤ 1000
    rw [e,abs_sub_comm]; exact weak s hs
  · have := f.early_right hs.1 (hs.2.trans tT) q
    push_cast at this
    change axis (plate j y s (l+n)) ≤ axis (plate j y X (l+n-n))+n
    rw [e]; omega
  · rcases f.last_step onr true Xt tT with h|⟨u,z,S⟩
    · exact .inl h
    right
    refine ⟨z,S.after,S.le,S.rest,fun late => ?_⟩
    rcases f.last_kind onr S tT with ⟨_,up,bare⟩|⟨far,mark,paid,sgn⟩
    · left
      obtain ⟨v,L⟩ := f.launch_right S.call late (S.le.trans tT) up bare
      refine ⟨v,L.before.trans S.call.lt,L.short,?_,L.seen,fun τ e c h h' h'' => L.calls τ e c h h' h''⟩
      have := L.deep
      change _ < ((j.data (baseAt j.A y (l+n-1)) v).depth false).val at this
      change n < ((j.data (baseAt j.A y (l+n-1)) v).depth false).val+1+1
      omega
    exact .inr ⟨far,u,z,f.last_pull (q:=false) onr S.call (S.le.trans tT) far mark paid f.homeR sgn⟩
  simp only [e]
  rcases f.last_step onl false Xt tT with h|⟨u,z,S⟩
  · left
    intro s hs
    have := h s hs
    simp only [signed,Bool.false_eq_true,ite_false] at this
    exact neg_le_neg_iff.mp this
  right
  rcases f.last_kind onl S tT with ⟨no,_⟩|⟨far,mark,paid,sgn⟩
  · cases no
  refine ⟨z,far,S.le,fun s hs => ?_,u,z,f.last_pull (q:=true) onl S.call (S.le.trans tT) far mark paid f.homeL sgn⟩
  have := S.rest s hs
  simp only [signed,Bool.false_eq_true,ite_false] at this
  exact neg_le_neg_iff.mp this

theorem near_ends (f : Frame j y l (l+n) a X E T) (fund : funded j.s) (Xt : X ≤ t) (tT : t ≤ T)
    (weak : ∀ s ∈ Set.Icc X t, |axis (plate j y s l)-axis (plate j y s (l+n))| ≤ 1000) :
    |axis (plate j y t l)-axis (plate j y t (l+n))| ≤ n := by
  have h₁ := (f.ends_left fund Xt tT weak).bound
  have h₂ := (f.ends_right fund Xt tT weak).bound
  have e : l+n-n = l := by omega
  simp only [e] at h₂
  change axis (plate j y t l) ≤ axis (plate j y t (l+n))+n at h₁
  change axis (plate j y t (l+n)) ≤ axis (plate j y t l)+n at h₂
  rw [abs_le]; constructor <;> omega

theorem climb_dates (f : Frame j y l (l+n) a X E T) (fund : funded j.s) (N : ℕ) :
    ∀ t ∈ Set.Icc X T, t ≤ X+(N:Time)*j.s.high →
      |axis (plate j y t l)-axis (plate j y t (l+n))| ≤ n := by
  have sh := f.short
  have onl : onRim l (l+n) l := .inl rfl
  have onr : onRim l (l+n) (l+n) := .inr (.inr (.inr rfl))
  induction N with
  | zero =>
    intro t ht h
    have : t = X := le_antisymm (by simpa using h) ht.1
    subst this
    have := f.start ht.2
    push_cast at this
    rwa [show (l:ℤ)+n-l = n by ring] at this
  | succ N ih =>
    intro t ht h
    refine f.near_ends fund ht.1 ht.2 fun s hs => ?_
    rcases le_total s (X+(N:Time)*j.s.high) with q|q
    · exact (ih s ⟨hs.1,hs.2.trans ht.2⟩ q).trans (by omega)
    have sT := hs.2.trans ht.2
    have near : s ≤ X+(N:Time)*j.s.high+100*j.s.high := by
      refine hs.2.trans (h.trans ?_)
      rw [←NNReal.coe_le_coe]
      push_cast
      linarith [j.s.high.coe_nonneg]
    have inn : X+(N:Time)*j.s.high ∈ Set.Icc X T := ⟨le_self_add,q.trans sT⟩
    have b := abs_le.mp (ih _ inn le_rfl)
    have d₁ := abs_le.mp (f.drift onl (f.startX.trans inn.1) q sT near)
    have d₂ := abs_le.mp (f.drift onr (f.startX.trans inn.1) q sT near)
    rw [abs_le]; constructor <;> omega
end Frame

/-- The clocks of the two outermost columns stay as close as a linked row would keep them. -/
theorem rim_bound : RimBound := by
  intro p d j y l r a X E T fund f t ht
  obtain ⟨n,rfl⟩ : ∃ n, r = l+n := ⟨r-l,by have := f.wide; omega⟩
  have pos : 0 < j.s.high := pos_high j
  obtain ⟨N,hN⟩ := exists_nat_ge (t/j.s.high)
  have := f.climb_dates fund N t ht (by
    refine le_trans ?_ le_add_self
    exact (div_le_iff₀ pos).mp hN)
  push_cast
  rwa [show (l:ℤ)+n-l = n by ring]
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.rim_bound
