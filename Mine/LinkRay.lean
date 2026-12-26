module

public import Mine.LinkCall
public import Gacs.Paper.S17Control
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

/-! §17.2. Stored support of more than n on one side gives a ray of n links on that side, with falling dates. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Bool} {E t v b lo : Time}

/-- The last call of an occupied column, from tests over the last upper dwell. -/
theorem link_seen (warm : j.M.P.upper ≤ lo) (room : lo+j.M.P.upper ≤ t)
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

/-- One link of a ray: a stored depth above n+1 was read off a linked neighbour whose depth was above n. -/
theorem ray_step {n : ℕ} (q : Seen j x t v b) (live : (j.data x t).kind.live)
    (deep : n+1 < ((j.data x t).depth r).val) :
    Linked j x r t v ∧ n < ((j.data (Gap15.near j.A x r) v).depth r).val := by
  have eq : j.data x t = j.data x b := by unfold data; rw [q.same]
  have now : (j.data x b).kind.live := by rw [←eq]; exact live
  have deep : n+1 < ((j.data x b).repair.depth r).val := by rw [eq] at deep; exact deep
  have cap := ((j.data x b).repair.depth r).property.2
  obtain ⟨⟨⟨adj,sib⟩,_⟩,more⟩ := (watch_iff _ _ (deep.trans_le cap)).mp
    (deep.trans_le (q.call.act.watch now r).1)
  have adj : (j.inputAt x v).adjacent r = true := adj
  have site := side_at adj
  have side : (Control.cells (j.inputAt x v)).side r = spot j (Gap15.near j.A x r) v := by
    change ((j.inputAt x v).side r).2.repair.toCell = _
    rw [site]; rfl
  have sib : siblings (spot j x v) ((Control.cells (j.inputAt x v)).side r) r := sib
  rw [side] at sib
  refine ⟨⟨⟨b,q⟩,live,sib⟩,?_⟩
  change n < (((j.inputAt x v).side r).2.depth r).val at more
  rwa [site] at more

theorem ray (n : ℕ) : ∀ {c : ℕ → ℤ} {t : Time}, (∀ i < n, Gap15.near j.A (c i) r = c (i+1)) →
    j.M.P.upper ≤ E → E+((2*n+1:ℕ):Time)*j.M.P.upper ≤ t →
    (∀ i ≤ n, ∀ u ∈ Set.Icc E t, guard j.M j.h (c i) u true) →
    (j.data (c 0) t).kind.live → n < ((j.data (c 0) t).depth r).val →
    ∃ T : ℕ → Time, T 0 = t ∧ ∀ i < n, Linked j (c i) r (T i) (T (i+1)) ∧ T (i+1) < T i ∧
      t < T (i+1)+((2*(i+1):ℕ):Time)*j.M.P.upper ∧ E+j.M.P.upper ≤ T (i+1) ∧
      n-(i+1) < ((j.data (c (i+1)) (T (i+1))).depth r).val := by
  induction n with
  | zero => intro c t _ _ _ _ _ _; exact ⟨fun _ => t,rfl,fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro c t line warm late tests live deep
    have two : E+j.M.P.upper ≤ t := by
      refine le_trans (add_le_add_right ?_ E) late
      exact le_mul_of_one_le_left zero_le (by exact_mod_cast (by omega : 1 ≤ 2*(n+1)+1))
    obtain ⟨v,b,q,_⟩ := link_seen warm two (tests 0 (Nat.zero_le _)) live
    obtain ⟨link,more⟩ := ray_step q live deep
    rw [line 0 (Nat.succ_pos n)] at more
    have vt : v < t := q.call.lt.trans_le q.le
    have rest : E+((2*n+1:ℕ):Time)*j.M.P.upper ≤ v := by
      have s := q.short
      rw [←NNReal.coe_lt_coe] at s
      rw [←NNReal.coe_le_coe] at late ⊢
      push_cast at s late ⊢
      linarith
    have lv := link.sib.2.1
    rw [line 0 (Nat.succ_pos n)] at lv
    obtain ⟨T,T0,h⟩ := ih (c:=fun i => c (i+1)) (t:=v) (fun i hi => line (i+1) (by omega)) warm rest
      (fun i hi u hu => tests (i+1) (by omega) u ⟨hu.1,hu.2.trans vt.le⟩) lv more
    refine ⟨fun k => k.casesOn t T,rfl,?_⟩
    rintro (_|i) hi
    · change Linked j (c 0) r t (T 0) ∧ T 0 < t ∧ t < T 0+_ ∧ _ ≤ T 0 ∧ _ < ((j.data (c 1) (T 0)).depth r).val
      rw [T0]
      refine ⟨link,vt,?_,?_,?_⟩
      · simpa using q.short
      · refine le_trans (add_le_add_right ?_ E) rest
        exact le_mul_of_one_le_left zero_le (by exact_mod_cast (by omega : 1 ≤ 2*n+1))
      simpa using more
    obtain ⟨l,f,s,e,m⟩ := h i (by omega)
    refine ⟨l,f,?_,e,?_⟩
    · change t < T (i+1)+_
      have s' := q.short
      rw [←NNReal.coe_lt_coe] at s s' ⊢
      push_cast at s s' ⊢
      linarith
    change _ < ((j.data (c (i+1+1)) (T (i+1))).depth r).val
    rwa [show n+1-(i+1+1) = n-(i+1) by omega]
end
end Gacs.Paper.Frontier.Stage
