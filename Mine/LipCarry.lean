module

public import Mine.LipRoad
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

/-! §17.2. Following a paid mark back to its source. A member whose pull timer runs got its mark from a
sibling whose timer runs too, or it stands at the tip, facing a matched member with long support behind it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {lo t v b : Time} {r k : Bool}

/-- The last call of an occupied column, from tests over the last upper dwell. -/
theorem seen_of (warm : j.M.P.upper ≤ lo) (room : lo+j.M.P.upper ≤ t)
    (tests : ∀ w ∈ Set.Icc lo t, guard j.M j.h x w true) (live : (j.data x t).kind.live) :
    ∃ v b, Seen j x t v b ∧ lo < b := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have pos : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  have view : Gap15.viewed j.A x t := by
    intro w wt tw
    have low : lo < w := lt_of_add_lt_add_right (room.trans_lt tw)
    have ck := tests w ⟨low.le,wt⟩
    exact ⟨⟨fun _ h _ => (h.not_gt (warm.trans_lt low)).elim,fun _ => ck⟩,ck⟩
  obtain ⟨f,l,f₀,z⟩ := Gap15.recent_live j.ground view live ((le_add_self).trans room)
  obtain ⟨b,bt,sw,eq,last₀⟩ := latest reg.right reg.finite x t
  have fresh : t < b+j.M.P.upper := f₀.trans_le (add_le_add_left (last₀ f l z) _)
  have low : lo < b := lt_of_add_lt_add_right (room.trans_lt fresh)
  obtain ⟨w,sw₀,wb,_⟩ := prior reg.finite (pos.trans (warm.trans_lt low)) sw
  have liveb : (Fifteen.atCell j.A ⟨x,b⟩).kind.live := by
    change (j.data x b).kind.live
    unfold data at *; rwa [eq] at live
  have old : j.M.L.present (j.h x w) := by
    rcases Fifteen.prior_live j.A j.ground (view b bt fresh).1 liveb with ⟨d,_⟩|⟨y,l,yp⟩
    · exact ((pos.trans (warm.trans_lt low)).ne' d).elim
    have pre : leftValue j.h x b (j.h x w) := ⟨w,wb.1,fun _ i d => throughout reg.right wb i.le d⟩
    rwa [left_unique pre l]
  obtain ⟨u,_,_,c⟩ := call_of wb sw₀ ((p.present j.n _).mp old) (view b bt fresh).2
  refine ⟨u,b,⟨c,bt,eq,?_,?_⟩,low⟩
  · intro w bw wt
    by_contra no
    obtain ⟨z,bz,zw,sz⟩ := change_between reg.right bw no
    exact bz.not_ge (last₀ z (zw.trans wt) sz)
  rw [two_mul,←add_assoc]
  exact fresh.trans (add_lt_add_left c.near _)

/-- The timer runs, the mark points to r, and the sign is k. -/
structure Carry (j : Stage p d) (x : ℤ) (r k : Bool) (t : Time) : Prop where
  kind : (j.data x t).kind = .member
  run : 0 < (j.data x t).syncWait.val
  mark : points (spot j x t).frozen r
  sign : (j.data x t).raise = k

theorem points_one {z : Pin} {r v : Bool} (h : points z r) (g : points z v) : v = r := by
  cases r <;> cases v <;> simp [points] at h g ⊢ <;> omega

theorem marked_of {z : Pin} {r : Bool} (h : points z r) : z.val ≠ 0 := by
  cases r <;> simp [points] at h <;> omega

theorem offset_size {s : Level} (a b : Age s) :
    -(s.U:ℤ) < 2*Fourteen.offset a b ∧ 2*Fourteen.offset a b ≤ s.U := by
  have : NeZero s.U := ⟨by have := stages s; omega⟩
  have h := Eight.representative (U:=s.U) ((b.val:ZMod s.U)-(a.val:ZMod s.U))
  unfold Fourteen.offset
  constructor <;> linarith [h.1,h.2.1]

/-- At the tip the call leaves the member at most one ahead of the matched member it faces. -/
theorem tip_ahead {s : Level} {x y z : Cell s} {e : ℤ} (m : Matched x y r) (up : 0 < jump k x y)
    (go : shifts x z e) (addr : z.addr = x.addr) (e₀ : e = 0 ∨ e = signed k 1) : Ahead k (s.U+1) z y := by
  intro a ha
  have hx : representsOn x (a-e) := shift_back go ha
  have nb := neighbours m
  have cd : centerDist z = centerDist x := by unfold centerDist; rw [addr]
  have big : |2*Fourteen.offset x.age y.age| ≤ s.U := by
    have := offset_size x.age y.age
    rw [abs_le]; constructor <;> omega
  rw [abs_le] at big
  refine ⟨_,offset_lift (y:=y) hx,?_⟩
  unfold potential height
  unfold jump at up
  rw [cd]
  rcases e₀ with rfl|rfl <;> cases k <;>
    simp only [signed,Bool.false_eq_true,ite_false,ite_true] at up ⊢ <;> constructor <;> omega

theorem timer_on {s : Level} {z : Control.D s} (h : 0 < (Control.meter z).val) :
    z.kind = .member ∧ 0 < z.syncWait.val := by
  by_cases m : z.kind = .member
  · have e : Control.meter z = z.syncWait := ite_eq_left m
    rw [e] at h
    exact ⟨m,h⟩
  have e : Control.meter z = 0 := ite_eq_right m
  rw [e] at h
  exact absurd h (lt_irrefl 0)

/-- One call that charges the timer of a marked member: its source is the sibling the mark points to, whose
timer runs as well, or it stands at the tip. -/
theorem trace_step (q : Seen j x t v b) (kind₀ : (j.data x t).kind = .member)
    (ok : Control.Gate.eligible (j.inputAt x v) (Control.slots (j.inputAt x v)))
    (mark : points (spot j x v).frozen r) (sgn : (j.data x v).raise = k) :
    (Linked j x r t v ∧ Carry j (Gap15.near j.A x r) r k v) ∨
    (Tipped j x r k (j.s.U+1) t v ∧ discrepancy (Control.cells (j.inputAt x v)) r ∧
      delta < (((j.data (Gap15.near j.A x r) v).depth r).val)) := by
  have here := ok.1
  have now : (j.data x b).kind = .member := by unfold data at *; rwa [q.same] at kind₀
  have mark : points (Control.cells (j.inputAt x v)).center.frozen r := mark
  have sgn : (j.inputAt x v).center.2.raise = k := sgn
  have kt : (j.data x t).kind.live := by rw [kind₀]; trivial
  obtain ⟨w,pw,cases⟩ := ok.2.2.2
  obtain rfl := points_one mark pw
  rcases cases with ⟨_,ak,wit⟩|⟨rec,_,rs,paid⟩
  · right
    have site := side_at (j:=j) wit.1
    have side : (Control.cells (j.inputAt x v)).side w = spot j (Gap15.near j.A x w) v := by
      change ((j.inputAt x v).side w).2.repair.toCell = _
      rw [site]; rfl
    have m : Matched (spot j x v) (spot j (Gap15.near j.A x w) v) w := by
      have := wit.2.2.1
      rwa [side] at this
    have up : 0 < jump k (spot j x v) (spot j (Gap15.near j.A x w) v) := by
      rw [sgn] at ak
      have ak : k = decide (0 < jump true (spot j x v) (spot j (Gap15.near j.A x w) v)) := by
        rw [ak]
        change decide (0 < jump true _ ((Control.cells (j.inputAt x v)).side w)) = _
        rw [side]; rfl
      have nb := neighbours m
      cases k
      · have := of_decide_eq_false ak.symm
        simp only [jump,signed,Bool.false_eq_true,ite_false,ite_true] at this ⊢
        omega
      exact of_decide_eq_true ak.symm
    have kv : (j.data x v).kind = .member := here
    have addr : (spot j x b).addr = (spot j x v).addr := addr_call q.call.act here now (spot_regular kv)
    refine ⟨⟨⟨b,q⟩,kind₀,m,?_⟩,wit.2.1,?_⟩
    · rw [spot_congr q.same]
      cases turned q.call.act here now with
      | stay h => exact tip_ahead m up h addr (.inl rfl)
      | rise _ bare => exact absurd bare (marked_of mark)
      | pull h => 
        refine tip_ahead m up h addr (.inr ?_)
        rw [sgn]; cases k <;> rfl
    have deep := wit.2.2.2.2.2.2.2.2
    rw [site] at deep
    exact deep
  left
  have site := side_at (j:=j) rec.1.1
  have side : (Control.cells (j.inputAt x v)).side w = spot j (Gap15.near j.A x w) v := by
    change ((j.inputAt x v).side w).2.repair.toCell = _
    rw [site]; rfl
  have paid : 0 < (Control.meter ((j.inputAt x v).side w).2).val := paid
  rw [site] at paid
  obtain ⟨kind,going⟩ := timer_on paid
  refine ⟨⟨⟨b,q⟩,kt,?_⟩,kind,going,?_,?_⟩
  · have := rec.1.2
    rwa [side] at this
  · have := rec.2.2
    rwa [side] at this
  rw [sgn,site] at rs
  exact rs.symm

theorem carry_step (c : Carry j x r k t) (q : Seen j x t v b) :
    (Linked j x r t v ∧ Carry j (Gap15.near j.A x r) r k v) ∨
    (Tipped j x r k (j.s.U+1) t v ∧ discrepancy (Control.cells (j.inputAt x v)) r ∧
      delta < (((j.data (Gap15.near j.A x r) v).depth r).val)) := by
  have eq : j.data x t = j.data x b := by unfold data; rw [q.same]
  have now : (j.data x b).kind = .member := by rw [←eq]; exact c.kind
  have run : 0 < (j.data x b).syncWait.val := by rw [←eq]; exact c.run
  have ok : Control.Gate.eligible (j.inputAt x v) (Control.slots (j.inputAt x v)) := by
    have w := Control.meter_write q.call.act now
    have w' : (j.data x b).syncWait = Control.syncClock (j.inputAt x v) := (ite_eq_left now).symm.trans w
    by_contra no
    rw [w',Control.syncClock,Control.Gate.clock,Control.Gate.charge,decide_eq_false no] at run
    exact absurd run (lt_irrefl 0)
  have here := ok.1
  obtain ⟨_,_,fz,rz⟩ := meter_call q.call.act here now run
  refine trace_step q c.kind ok ?_ ?_
  · have := c.mark
    unfold spot at this
    rw [eq] at this
    change points (j.data x b).repair.frozen r at this
    rwa [fz] at this
  change (j.inputAt x v).center.2.raise = k
  rw [←rz,←eq]; exact c.sign

/-- Siblings show no defect between them. -/
theorem no_tip (link : siblings (spot j x v) (spot j (Gap15.near j.A x r) v) r)
    (adj : (j.inputAt x v).adjacent r = true) :
    ¬discrepancy (Control.cells (j.inputAt x v)) r := by
  intro h
  apply h.2
  have site : (Control.cells (j.inputAt x v)).side r = spot j (Gap15.near j.A x r) v := by
    change ((j.inputAt x v).side r).2.repair.toCell = _
    rw [side_at adj]; rfl
  rw [site]
  change consistentTime (spot j x v) _
  exact (link_facts _ _ _ link).1
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.carry_step
