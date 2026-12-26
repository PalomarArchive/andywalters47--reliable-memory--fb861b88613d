module

public import Mine.EarlyHold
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

/-! §17.2. One end of a linked, unmarked row. For the first 76 dwells after such a row the outermost column
stays below the bound a linked row would give it. If it starts on the bound, the row descends all the way, the
second column must move first, and each of the two waits more than 63 calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x x' y : ℤ} {a s t u b X T : Time} {q : Bool}

/-- A free cell saw its linked neighbour exactly one ahead. -/
theorem ahead_read {α : ℤ} (next : Gap15.near j.A x q = x') (l : member j.A x u)
    (l' : member j.A x' u) (test : guard j.M j.h x u true)
    (link : siblings (atCell j.A ⟨x,u⟩) (atCell j.A ⟨x',u⟩) q)
    (go : mayMarch (Control.cells (j.inputAt x u)) ∨ Control.paidCut (j.inputAt x u))
    (ha : representsOn (j.data x u).repair.toCell α) :
    ∃ b, representsOn (j.data x' u).repair.toCell b ∧
      Seventeen.height (j.data x' u).repair.toCell b = Seventeen.height (j.data x u).repair.toCell α+1 := by
  obtain ⟨adj,side⟩ := j.contact_on (r:=q) (by rw [next];exact link.2.2.2.1) l (by rw [next]; exact l') test
  rw [next] at side
  have e := congrArg (fun w => w.2.repair.toCell) side
  change (Control.cells (j.inputAt x u)).side q = (j.data x' u).repair.toCell at e
  have m : Matched (j.data x u).repair.toCell (j.data x' u).repair.toCell q := j.open_match l l' link
  rcases go with go|cut
  swap
  · have ok := cut.2.2.2.2 l cut.2.2.1 q adj (by rw [e]; exact l') (by rw [e]; exact link)
    rw [e] at ok
    exact cut_ahead m cut.1 ok ha
  have more := go.2.2 q adj (by rw [e]; exact link)
  rw [e] at more
  exact one_ahead m link (more.resolve_right fun hp => hp.2.2.1 l') go.2.1 ha

structure Side (j : Stage p d) (y : ℤ) (q : Bool) (m₀ m₁ m₂ e : ℕ) (n : ℤ) (a X T : Time) : Prop where
  run₀ : MemberRun j.A (baseAt j.A y m₀) a T
  run₁ : MemberRun j.A (baseAt j.A y m₁) a T
  runₑ : MemberRun j.A (baseAt j.A y e) a T
  top₀ : ∀ t ∈ Set.Icc a T, (plate j y t m₀).age.on+4*j.s.Q < j.s.U
  top₁ : ∀ t ∈ Set.Icc a T, (plate j y t m₁).age.on+4*j.s.Q < j.s.U
  topₑ : ∀ t ∈ Set.Icc a T, (plate j y t e).age.on+4*j.s.Q < j.s.U
  seat₀ : ∀ t ∈ Set.Icc a T, (plate j y t m₀).addr.val = (m₀:ℤ)
  seat₁ : ∀ t ∈ Set.Icc a T, (plate j y t m₁).addr.val = (m₁:ℤ)
  seatₑ : ∀ t ∈ Set.Icc a T, (plate j y t e).addr.val = (e:ℤ)
  bare₀ : ∀ t ∈ Set.Icc a X, (plate j y t m₀).frozen.val = 0
  bare₁ : ∀ t ∈ Set.Icc a X, (plate j y t m₁).frozen.val = 0
  bareₑ : ∀ t ∈ Set.Icc a X, (plate j y t e).frozen.val = 0
  next₀ : Gap15.near j.A (baseAt j.A y m₀) q = baseAt j.A y m₁
  next₁ : Gap15.near j.A (baseAt j.A y m₁) q = baseAt j.A y m₂
  link₀ : ∀ t ∈ Set.Icc a T, siblings (plate j y t m₀) (plate j y t m₁) q
  link₁ : ∀ t ∈ Set.Icc a X, siblings (plate j y t m₁) (plate j y t m₂) q
  mem₂ : ∀ t ∈ Set.Icc a X, member j.A (baseAt j.A y m₂) t
  far₁ : ∀ t ∈ Set.Icc a X, Far (n-1) (plate j y t m₁) (plate j y t e)
  far₂ : ∀ t ∈ Set.Icc a X, Far (n-2) (plate j y t m₂) (plate j y t e)
  dist : (e:ℤ) = m₀+n ∨ (m₀:ℤ) = e+n
  small : 3 ≤ n ∧ n ≤ 24
  warm : a+2*j.s.high ≤ X
  order : X ≤ T

/-- Two member columns with close lifts have close stored heights. -/
theorem axis_near {x y : Cell j.s} {k : ℤ} (h : Far k x y) (hk : k ≤ 200)
    (hx : x.age.on+4*j.s.Q < j.s.U) (hy : y.age.on+4*j.s.Q < j.s.U)
    (rx : regularMember x) (ry : regularMember y) : |axis x-axis y| ≤ k := by
  obtain ⟨b,hb,d⟩ := h _ (lift_self x)
  have := near_val hx hy rx ry hb (d.trans hk)
  rwa [this] at d

namespace Side
variable {m₀ m₁ m₂ e : ℕ} {n : ℤ}

/-- An unmarked column was no higher at an earlier date, within 3 dwells. -/
theorem lower_before {m : ℕ} (run : MemberRun j.A (baseAt j.A y m) u X)
    (top : ∀ w ∈ Set.Icc u X, (plate j y w m).age.on+4*j.s.Q < j.s.U)
    (bare : ∀ w ∈ Set.Icc u X, (plate j y w m).frozen.val = 0) (late : X ≤ u+3*j.s.high) :
    (plate j y u m).age.on ≤ (plate j y X m).age.on := by
  obtain ⟨n,cost,k,kn,sh⟩ := climb run bare
  have small := few (c:=3) cost (by exact_mod_cast late)
  have := LipCount.val_shift sh (top u ⟨le_rfl,run.first⟩) (top X ⟨run.first,le_rfl⟩)
    (by omega) (by omega)
  change ((plate j y X m).age.on:ℤ) = (plate j y u m).age.on+k at this
  omega

variable (z : Side j y q m₀ m₁ m₂ e n a X T)
include z

theorem inX : X ∈ Set.Icc a T := ⟨le_self_add.trans z.warm,z.order⟩

theorem reg₀ (ht : t ∈ Set.Icc a T) : regularMember (plate j y t m₀) := j.registered (z.run₀.live t ht)
theorem reg₁ (ht : t ∈ Set.Icc a T) : regularMember (plate j y t m₁) := j.registered (z.run₁.live t ht)
theorem regₑ (ht : t ∈ Set.Icc a T) : regularMember (plate j y t e) := j.registered (z.runₑ.live t ht)

theorem pair (ht : t ∈ Set.Icc a T) : |axis (plate j y t m₀)-axis (plate j y t m₁)| ≤ 1 := by
  have m := j.open_match (z.run₀.live t ht) (z.run₁.live t ht) (z.link₀ t ht)
  exact axis_near (k:=1) (close_of_link m (z.link₀ t ht)) (by norm_num) (z.top₀ t ht) (z.top₁ t ht)
    (z.reg₀ ht) (z.reg₁ ht)

theorem span : |axis (plate j y X m₁)-axis (plate j y X e)| ≤ n-1 :=
  axis_near (z.far₁ X ⟨z.inX.1,le_rfl⟩) (by have := z.small; omega) (z.top₁ X z.inX) (z.topₑ X z.inX)
    (z.reg₁ z.inX) (z.regₑ z.inX)

theorem high₀ (ht : t ∈ Set.Icc a T) :
    axis (plate j y t m₀) = 2*(plate j y t m₀).age.on+|(m₀:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,z.seat₀ t ht]
theorem high₁ (ht : t ∈ Set.Icc a T) :
    axis (plate j y t m₁) = 2*(plate j y t m₁).age.on+|(m₁:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,z.seat₁ t ht]
theorem highₑ (ht : t ∈ Set.Icc a T) :
    axis (plate j y t e) = 2*(plate j y t e).age.on+|(e:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,z.seatₑ t ht]

/-- The outer column free at u: the second column is exactly one ahead there. -/
theorem lead (ht : u ∈ Set.Icc a T)
    (go : mayMarch (Control.cells (j.inputAt (baseAt j.A y m₀) u)) ∨
      Control.paidCut (j.inputAt (baseAt j.A y m₀) u)) :
    axis (plate j y u m₁) = axis (plate j y u m₀)+1 := by
  obtain ⟨b,hb,h⟩ := ahead_read z.next₀ (z.run₀.live u ht) (z.run₁.live u ht) (z.run₀.tests u ht)
    (z.link₀ u ht) go (lift_self _)
  change Seventeen.height (plate j y u m₁) b = axis (plate j y u m₀)+1 at h
  have v := near_val (z.top₀ u ht) (z.top₁ u ht) (z.reg₀ ht) (z.reg₁ ht) hb (by
    change |axis (plate j y u m₀)-_| ≤ 200
    rw [h,sub_add_cancel_left]; norm_num)
  rw [v] at h
  exact h

/-- On the bound, the second column is still in its pause at X. -/
theorem wait₁ (edge : axis (plate j y X m₀) = axis (plate j y X e)+n) :
    65 ≤ (j.data (baseAt j.A y m₁) X).marchWait.val := by
  have inX := z.inX
  have hsp := abs_le.mp z.span
  have hpr := abs_le.mp (z.pair inX)
  by_contra! low
  obtain ⟨u,au,uX,back,call⟩ := (z.run₁.until inX.1 inX.2).latest z.warm
  have hu : u ∈ Set.Icc a T := ⟨au,uX.le.trans inX.2⟩
  have hu' : u ∈ Set.Icc a X := ⟨au,uX.le⟩
  have step := j.physical (atTime j.h u) (baseAt j.A y m₁) _ call
  have here := z.run₁.live u hu
  have now := z.run₁.live X inX
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have ty := z.top₁ u hu
  have go := LipCount.low_free step here now (Nat.le_of_lt_succ low)
  have same := (LipCount.low_call step here now (Nat.le_of_lt_succ low)).2.2
  change (plate j y X m₁).age = (plate j y u m₁).age at same
  obtain ⟨b,hb,h⟩ := ahead_read z.next₁ here (z.mem₂ u hu') (z.run₁.tests u hu) (z.link₁ u hu') go
    (lift_self _)
  obtain ⟨c,hc,g⟩ := z.far₂ u hu' b hb
  change Seventeen.height (plate j y u m₂) b = axis (plate j y u m₁)+1 at h
  have sm := z.small
  have v : c = (plate j y u e).age.on := by
    refine near_val ty (z.topₑ u hu) (z.reg₁ hu) (z.regₑ hu) hc ?_
    change |axis (plate j y u m₁)-_| ≤ 200
    rw [abs_le] at g ⊢
    constructor <;> linarith [g.1,g.2]
  rw [v] at g
  change |_-axis (plate j y u e)| ≤ _ at g
  rw [abs_le] at g
  have before := lower_before (y:=y) (m:=e) (u:=u) (X:=X)
    ⟨z.runₑ.ground,uX.le,fun w hw => z.runₑ.live w ⟨au.trans hw.1,hw.2.trans inX.2⟩,
      fun w hw => z.runₑ.tests w ⟨au.trans hw.1,hw.2.trans inX.2⟩⟩
    (fun w hw => z.topₑ w ⟨au.trans hw.1,hw.2.trans inX.2⟩)
    (fun w hw => z.bareₑ w ⟨au.trans hw.1,hw.2⟩)
    (back.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have e₁ := z.highₑ hu
  have e₂ := z.highₑ inX
  have e₃ := z.high₁ hu
  have e₄ := z.high₁ inX
  rw [same] at e₄
  omega

/-- On the bound, so is the outer column. -/
theorem wait₀ (edge : axis (plate j y X m₀) = axis (plate j y X e)+n) :
    65 ≤ (j.data (baseAt j.A y m₀) X).marchWait.val := by
  have inX := z.inX
  have hsp := abs_le.mp z.span
  have hpr := abs_le.mp (z.pair inX)
  by_contra! low
  obtain ⟨u,au,uX,back,call⟩ := (z.run₀.until inX.1 inX.2).latest z.warm
  have hu : u ∈ Set.Icc a T := ⟨au,uX.le.trans inX.2⟩
  have step := j.physical (atTime j.h u) (baseAt j.A y m₀) _ call
  have here := z.run₀.live u hu
  have now := z.run₀.live X inX
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have ty := z.top₀ u hu
  have go := LipCount.low_free step here now (Nat.le_of_lt_succ low)
  have same := (LipCount.low_call step here now (Nat.le_of_lt_succ low)).2.2
  change (plate j y X m₀).age = (plate j y u m₀).age at same
  have h := z.lead hu go
  have before := lower_before (y:=y) (m:=m₁) (u:=u) (X:=X)
    ⟨z.run₁.ground,uX.le,fun w hw => z.run₁.live w ⟨au.trans hw.1,hw.2.trans inX.2⟩,
      fun w hw => z.run₁.tests w ⟨au.trans hw.1,hw.2.trans inX.2⟩⟩
    (fun w hw => z.top₁ w ⟨au.trans hw.1,hw.2.trans inX.2⟩)
    (fun w hw => z.bare₁ w ⟨au.trans hw.1,hw.2⟩)
    (back.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have e₁ := z.high₁ hu
  have e₂ := z.high₁ inX
  have e₃ := z.high₀ hu
  have e₄ := z.high₀ inX
  rw [same] at e₄
  omega

omit z in
theorem sub (m : ℕ) (run : MemberRun j.A (baseAt j.A y m) a T) (hs : a ≤ s) (st : s ≤ t) (tT : t ≤ T) :
    MemberRun j.A (baseAt j.A y m) s t :=
  ⟨run.ground,st,fun w hw => run.live w ⟨hs.trans hw.1,hw.2.trans tT⟩,
    fun w hw => run.tests w ⟨hs.trans hw.1,hw.2.trans tT⟩⟩

/-- On the bound, neither of the two moves for 63 lower dwells, and the outer one is still in its pause. -/
theorem stuck (edge : axis (plate j y X m₀) = axis (plate j y X e)+n) (Xt : X ≤ t) (tT : t ≤ T)
    (short : t ≤ X+(63:ℕ)*j.M.P.lower) :
    (plate j y t m₀).age.on = (plate j y X m₀).age.on ∧
      65 ≤ (j.data (baseAt j.A y m₀) t).marchWait.val ∧ (j.data (baseAt j.A y m₀) t).syncWait.val ≤ 64 := by
  have inX := z.inX
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have hsp := abs_le.mp z.span
  have hpr := abs_le.mp (z.pair inX)
  have count {n : ℕ} {w : Time} (wt : w ≤ t) (cost : X+(n:Time)*j.M.P.lower ≤ w+j.M.P.lower) : n ≤ 64 := by
    by_contra! more
    have pos := j.M.P.pos
    have r := mul_le_mul_of_nonneg_right (show (65:Time) ≤ n by exact_mod_cast more)
      (zero_le : 0 ≤ j.M.P.lower)
    rw [←NNReal.coe_lt_coe] at pos
    rw [←NNReal.coe_le_coe] at r short cost wt
    push_cast at pos r short cost wt
    linarith
  have second (w : Time) (Xw : X ≤ w) (wt : w ≤ t) :
      (plate j y w m₁).age.on = (plate j y X m₁).age.on := by
    obtain ⟨n,cost,h⟩ := hold (K:=0) (M:=65) (sub m₁ z.run₁ inX.1 Xw (wt.trans tT))
      (fun v hv => z.top₁ v ⟨inX.1.trans hv.1,hv.2.trans (wt.trans tT)⟩)
      (cold_sync (z.run₁.until inX.1 inX.2) z.warm (z.bare₁ X ⟨inX.1,le_rfl⟩)).le (z.wait₁ edge)
    have := count wt cost
    exact (h (by omega) (by omega)).1
  have run := sub m₀ z.run₀ inX.1 Xt tT
  have top (w : Time) (hw : w ∈ Set.Icc X t) := z.top₀ w ⟨inX.1.trans hw.1,hw.2.trans tT⟩
  have inside : X ∈ Set.Icc X t := ⟨le_rfl,Xt⟩
  have main : j.fundedAt (baseAt j.A y m₀) X t (fun n c => c.kind = .member ∧
      c.repair.age.on+4*j.s.Q < j.s.U ∧ (n ≤ 128 → c.syncWait.val ≤ n ∧
        c.repair.age.on = (plate j y X m₀).age.on ∧ 65 ≤ c.marchWait.val)) := by
    refine pay_calls _ Xt (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live X inside,top X inside,fun _ => ⟨(cold_sync (z.run₀.until inX.1 inX.2) z.warm
        (z.bare₀ X ⟨inX.1,le_rfl⟩)).le,rfl,z.wait₀ edge⟩⟩ (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u ub near _ follow n _ ⟨m,ty,old⟩
    have now := run.live b ⟨ab.le,bt⟩
    have tb := top b ⟨ab.le,bt⟩
    refine ⟨now,tb,fun nK => ?_⟩
    obtain ⟨sy,age,cw⟩ := old (by omega)
    have sync := LipCount.sync_step follow m now
    change (j.data _ b).syncWait.val ≤ (j.data _ u).syncWait.val+1 at sync
    have still : (j.data (baseAt j.A y m₀) b).repair.age.on = (plate j y X m₀).age.on := by
      cases LipCount.turned follow m now with
      | stay h =>
        have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
        change ((j.data _ b).repair.age.on:ℤ) = (j.data _ u).repair.age.on+0 at this
        omega
      | rise h _ due full => change (j.data _ u).marchWait.val = 1 at due; omega
      | pull _ _ paid _ _ =>
        have := LipCount.permitted_full m paid
        change (j.data _ u).syncWait.val = 128 at this
        omega
    refine ⟨by omega,still,?_⟩
    by_contra! low
    have go := LipCount.low_free follow m now (Nat.le_of_lt_succ low)
    have uX : X ≤ u+j.s.high := ab.le.trans near.le
    have au : a ≤ u := by
      have := z.warm.trans uX
      rw [two_mul,←add_assoc] at this
      exact le_self_add.trans (le_of_add_le_add_right this)
    have hu : u ∈ Set.Icc a T := ⟨au,ub.le.trans (bt.trans tT)⟩
    have h := z.lead hu go
    have low₁ : (plate j y u m₁).age.on ≤ (plate j y X m₁).age.on := by
      rcases le_total X u with Xu|uX'
      · exact (second u Xu (ub.le.trans bt)).le
      refine lower_before (sub m₁ z.run₁ au uX' inX.2)
        (fun w hw => z.top₁ w ⟨au.trans hw.1,hw.2.trans inX.2⟩)
        (fun w hw => z.bare₁ w ⟨au.trans hw.1,hw.2⟩) (uX.trans ?_)
      refine add_le_add_right ?_ _
      calc j.s.high = 1*j.s.high := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have e₁ := z.high₁ hu
    have e₂ := z.high₁ inX
    have e₃ := z.high₀ hu
    have e₄ := z.high₀ inX
    change (plate j y u m₀).age.on = _ at age
    rw [age] at e₃
    omega
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  have := count le_rfl cost
  obtain ⟨c₁,c₂,c₃⟩ := c (by omega)
  exact ⟨c₂,c₃,by omega⟩

/-- For 76 dwells after an ordinary row its end stays within the bound of that row. -/
theorem early (Xt : X ≤ t) (tT : t ≤ T) (short : t ≤ X+76*j.s.high) :
    axis (plate j y t m₀) ≤ axis (plate j y X e)+n := by
  have inX := z.inX
  have ht : t ∈ Set.Icc a T := ⟨inX.1.trans Xt,tT⟩
  have hsp := abs_le.mp z.span
  have hpr := abs_le.mp (z.pair inX)
  have h₀ := z.high₀ inX
  have hₜ := z.high₀ ht
  have hₑ := z.highₑ inX
  have dist := z.dist
  rcases eq_or_ne (axis (plate j y X m₀)) (axis (plate j y X e)+n) with edge|free
  · suffices (plate j y t m₀).age.on = (plate j y X m₀).age.on by rw [hₜ,this]; omega
    rcases le_total t (X+(63:ℕ)*j.M.P.lower) with h|h
    · exact (z.stuck edge Xt tT h).1
    have mid : X ≤ X+(63:ℕ)*j.M.P.lower := le_self_add
    obtain ⟨age,cw,sy⟩ := z.stuck edge mid (h.trans tT) le_rfl
    obtain ⟨n,cost,g⟩ := hold (sub m₀ z.run₀ (inX.1.trans mid) h tT)
      (fun w hw => z.top₀ w ⟨(inX.1.trans mid).trans hw.1,hw.2.trans tT⟩) sy cw
    have cost' : X+((n+63:ℕ):Time)*j.M.P.lower ≤ t+j.M.P.lower := by
      refine le_trans (le_of_eq ?_) cost
      push_cast; ring
    have := few (c:=76) cost' (by exact_mod_cast short)
    exact (g (by omega) (by omega)).1.trans age
  have two : axis (plate j y X m₀) ≤ axis (plate j y X e)+n-2 := by
    have le : axis (plate j y X m₀) ≤ axis (plate j y X e)+n := by linarith [hsp.2,hpr.2]
    have lt := lt_of_le_of_ne le free
    clear free hsp hpr hₜ le
    rw [h₀,hₑ] at lt ⊢
    clear h₀ hₑ
    rcases abs_cases ((m₀:ℤ)-center j.s) with ⟨p₁,_⟩|⟨p₁,_⟩ <;>
      rcases abs_cases ((e:ℤ)-center j.s) with ⟨p₂,_⟩|⟨p₂,_⟩ <;> rw [p₁,p₂] at lt ⊢ <;> omega
  obtain ⟨n,cost,g⟩ := one_rise (sub m₀ z.run₀ inX.1 Xt tT)
    (fun w hw => z.top₀ w ⟨inX.1.trans hw.1,hw.2.trans tT⟩)
    (cold_sync (z.run₀.until inX.1 inX.2) z.warm (z.bare₀ X ⟨inX.1,le_rfl⟩))
  have := few (c:=76) cost (by exact_mod_cast short)
  have rise : (plate j y t m₀).age.on ≤ (plate j y X m₀).age.on+1 := g (by omega)
  omega
end Side
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Side.early
