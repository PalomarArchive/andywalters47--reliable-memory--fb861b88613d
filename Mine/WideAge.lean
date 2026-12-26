module

public import Mine.WideOuter
public import Mine.FrameSeam
public import Mine.LipFinal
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

/-! A lip at age zero is never pulled back across the final tick. The mark of such a pull comes from
inside the opening. Followed to its source it runs through to the opposite rim, whose age would then have
to lie before the final tick too. No hypothesis on loads or marks is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount Chain
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {c m : ℕ → ℤ} {n i : ℕ} {r : Bool} {a X E T t : Time}

/-- A ray that starts in the third column at the last date reaches the far end. -/
theorem Lane.cross_from (L : Lane j c m n r a X E T) (big : 100000 ≤ j.s.U) {v₀ v e : ℤ} {k : Bool}
    (S : Station j c m n r k T v₀ 2 T v e) (room : E+60*j.M.P.upper ≤ T) :
    ∃ t v e, Station j c m n r k T v₀ n t v e := by
  have go : ∀ i, 2 ≤ i → i ≤ n → ∃ t v e, Station j c m n r k T v₀ i t v e := by
    intro i two
    induction i, two using Nat.le_induction with
    | base => exact fun _ => ⟨T,v,e,S⟩
    | succ i h ih =>
      intro le
      obtain ⟨t,v,e,S⟩ := ih (by omega)
      have sh := L.short
      have low : E+j.M.P.upper ≤ t := by
        have g := S.ago
        have sz : ((2*i+3:ℕ):Time) ≤ 59 := by exact_mod_cast (by omega : 2*i+3 ≤ 59)
        have q := mul_le_mul_of_nonneg_right sz (zero_le : 0 ≤ j.M.P.upper)
        rw [←NNReal.coe_le_coe] at g q room ⊢
        push_cast at g q room ⊢
        linarith
      obtain ⟨σ,v',e',S',_⟩ := S.step L (by omega) big low le_rfl
      exact ⟨σ,v',e',S'⟩
  exact go n (by have := L.long; omega) le_rfl

theorem Lane.lip_stays (L : Lane j c m n r a X E T) (big : 100000 ≤ j.s.U)
    (room : E+60*j.M.P.upper ≤ T) (zero : (spot j (c 1) T).age.on = 0)
    (ok : Control.Gate.eligible (j.inputAt (c 1) T) (Control.slots (j.inputAt (c 1) T)))
    (mark : points (spot j (c 1) T).frozen r) (down : (j.data (c 1) T).raise = false)
    (fit : Matched (spot j (c 1) T) (spot j (c 2) T) r)
    (front : 0 < jump false (spot j (c 1) T) (spot j (c 2) T))
    (out : ∀ i ≤ n, spread j m i = spread j m 0+i)
    (far : ∀ t, a ≤ t → t ≤ T → T ≤ t+60*j.M.P.upper → 4*(spot j (c n) t).age.on < j.s.U) : False := by
  have long := L.long
  have sh := L.short
  have aT : a ≤ T := (le_self_add.trans L.startE).trans (le_self_add.trans room)
  have on1 : laneRim n 1 := .inr (.inl rfl)
  have mem1 := L.run 1 on1 T ⟨aT,le_rfl⟩
  have mem2 : (spot j (c 2) T).kind = .member := fit.that.1
  have p1 : (spot j (c 1) T).addr.val = m 1 := L.addr 1 on1 T ⟨aT,le_rfl⟩
  have at2 : place (spot j (c 2) T) = m 2 := by
    rw [(member_place (legal_spot j _ T) mem2).2.2,fit.next,p1,←L.seat 1 (by omega)]
  have at1 : place (spot j (c 1) T) = m 1 := by
    rw [(member_place (legal_spot j _ T) mem1).2.2,p1]
  have d1 : centerDist (spot j (c 1) T) = spread j m 0+1 := by
    rw [place_dist at1 mem1]; exact out 1 (by omega)
  have d2 : centerDist (spot j (c 2) T) = spread j m 0+2 := by
    rw [place_dist at2 mem2]; exact out 2 (by omega)
  let off := Fourteen.offset (spot j (c 1) T).age (spot j (c 2) T).age
  have low : off ≤ -1 := by
    simp only [jump,signed,Bool.false_eq_true,ite_false,d1,d2] at front
    change _ < -(2*off+_-_) at front
    omega
  have size := offset_size (spot j (c 1) T).age (spot j (c 2) T).age
  change -(j.s.U:ℤ) < 2*off ∧ 2*off ≤ j.s.U at size
  have rep : representsOn (spot j (c 1) T) 0 := by simp [representsOn,zero]
  have lift : representsOn (spot j (c 2) T) (0+off) := offset_lift rep
  have next := L.next 1 (by omega)
  have start : ∃ v e, Station j c m n r false T (spread j m 0-2) 2 T v e := by
    refine ⟨height (spot j (c 2) T) (0+off),if off = -1 then 0 else j.s.U,?_⟩
    have h2 : height (spot j (c 2) T) (0+off) = 2*off+(spread j m 0+2) := by
      unfold height; rw [d2]; ring
    have drive : Drive j c n r false 2 T (if off = -1 then 0 else j.s.U) := by
      obtain ⟨w,pw,cases⟩ := ok.2.2.2
      obtain rfl := points_one mark pw
      rcases cases with ⟨_,_,wit⟩|⟨rec,_,rs,paid⟩
      · have site := side_at (j:=j) wit.1
        have deep := wit.2.2.2.2.2.2.2.2
        rw [site,next] at deep
        have deep : 21 < ((j.data (c 2) T).depth w).val := deep
        by_cases one : off = -1
        · exfalso
          -- a tip is no layer; at one step behind the pair would be one
          have side : (Control.cells (j.inputAt (c 1) T)).side w = spot j (c 2) T := by
            change ((j.inputAt (c 1) T).side w).2.repair.toCell = _
            rw [site,next]; rfl
          apply wit.2.1.2
          rw [side]
          change consistentTime (spot j (c 1) T) (spot j (c 2) T)
          have cutAge : (spot j (c 2) T).age.on = j.s.U-1 := by
            have h : representsOn (spot j (c 2) T) (((j.s.U-1:ℕ):ℤ)) := by
              unfold representsOn at lift ⊢
              rw [←lift,one]
              have : ((j.s.U-1:ℕ):ℤ) = (j.s.U:ℤ)-1 := by omega
              rw [this]; push_cast; simp
            obtain ⟨q,e⟩ := lifts_differ (lift_self (spot j (c 2) T)) h
            have lt := on_lt (spot j (c 2) T).age
            have lt' : ((spot j (c 2) T).age.on:ℤ) < j.s.U := by exact_mod_cast lt
            have nn : (0:ℤ) ≤ ((spot j (c 2) T).age.on:ℤ) := Int.natCast_nonneg _
            have cst : ((j.s.U-1:ℕ):ℤ) = (j.s.U:ℤ)-1 := by omega
            have bigz : (100000:ℤ) ≤ j.s.U := by exact_mod_cast big
            rw [cst] at e
            have : q = 0 := by
              have a : q < 1 := by by_contra! h; nlinarith
              have b : -1 < q := by by_contra! h; nlinarith
              omega
            subst this
            omega
          exact turn_link (by unfold Thirteen.ahead; omega) zero cutAge
        rw [ite_eq_right one]
        exact .deep (by omega) rfl (by change (spot j (c 2) T).kind.live; rw [mem2]; trivial) (by omega)
      have site := side_at (j:=j) rec.1.1
      have side : (Control.cells (j.inputAt (c 1) T)).side w = spot j (c 2) T := by
        change ((j.inputAt (c 1) T).side w).2.repair.toCell = _
        rw [site,next]; rfl
      have paid : 0 < (Control.meter ((j.inputAt (c 1) T).side w).2).val := paid
      rw [site,next] at paid
      obtain ⟨kind,going⟩ := timer_on paid
      have link : siblings (spot j (c 1) T) (spot j (c 2) T) w := by
        have := rec.1.2
        rwa [side] at this
      have pts : points (spot j (c 2) T).frozen w := by
        have := rec.2.2
        rwa [side] at this
      have rs : (j.data (c 1) T).raise = (j.data (c 2) T).raise := by
        have rs := rs
        rw [site,next] at rs
        exact rs
      have one : off = -1 := by
        obtain ⟨b,g,near⟩ := close_of_link fit link 0 rep
        obtain ⟨q,e⟩ := lifts_differ lift g
        unfold height at near
        rw [d1,d2,abs_le] at near
        have bigz : (100000:ℤ) ≤ j.s.U := by exact_mod_cast big
        have : q = 0 := by
          have a : q < 1 := by by_contra! h; nlinarith
          have b : -1 < q := by by_contra! h; nlinarith
          omega
        subst this
        omega
      rw [ite_eq_left one]
      exact .carry (by omega) rfl ⟨kind,going,pts,by rw [←rs]; exact down⟩
    refine ⟨fun _ => drive,?_,?_,le_rfl,le_self_add,at2,⟨0+off,lift,fun _ => rfl,fun h => absurd mem2 h⟩,?_,?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · simp only [signed,Bool.false_eq_true,ite_false]; rw [h2]; push_cast; omega
    simp only [signed,Bool.false_eq_true,ite_false]; rw [h2]; push_cast; split_ifs <;> omega
  obtain ⟨v,e,S⟩ := start
  obtain ⟨t,v,e,S⟩ := L.cross_from big S room
  have ago : T ≤ t+60*j.M.P.upper := S.ago.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*n+3 ≤ 60)) zero_le) t)
  have at_ : a ≤ t := by
    have h := (add_le_add_left L.startE (60*j.M.P.upper)).trans room
    have := le_of_add_le_add_right (h.trans ago)
    exact le_self_add.trans this
  have mem := L.run n (.inr (.inr (.inr rfl))) t ⟨at_,S.le⟩
  have old := far t at_ S.le ago
  obtain ⟨b,q⟩ := S.rank
  obtain ⟨y,hy⟩ := q.member mem
  have lo := S.lo
  have up := S.up
  have most := S.most
  have dn : centerDist (spot j (c n) t) = spread j m 0+n := by
    rw [place_dist S.at_ mem]; exact out n le_rfl
  have ax : axis (spot j (c n) t) = 2*(spot j (c n) t).age.on+(spread j m 0+n) := by
    unfold axis height; rw [dn]
  rw [ax] at hy
  simp only [signed,Bool.false_eq_true,ite_false] at lo up
  have bigz : (100000:ℤ) ≤ j.s.U := by exact_mod_cast big
  have nn : (0:ℤ) ≤ ((spot j (c n) t).age.on:ℤ) := Int.natCast_nonneg _
  have oldz : 4*((spot j (c n) t).age.on:ℤ) < j.s.U := by exact_mod_cast old
  have shz : (n:ℤ) ≤ 24 := by exact_mod_cast sh
  have y1 : y ≤ -1 := by by_contra! h; nlinarith
  nlinarith

/-- The same from what is seen at the lip and at the two rims. -/
theorem Lane.lip_rises (L : Lane j c m n r a X E T) (big : 100000 ≤ j.s.U)
    (room : E+60*j.M.P.upper ≤ T) (zero : (spot j (c 1) T).age.on = 0)
    (ok : Control.Gate.eligible (j.inputAt (c 1) T) (Control.slots (j.inputAt (c 1) T)))
    (mark : points (spot j (c 1) T).frozen r) (down : (j.data (c 1) T).raise = false)
    (fit : Matched (spot j (c 1) T) (spot j (c 2) T) r)
    (front : 0 < jump false (spot j (c 1) T) (spot j (c 2) T))
    (rear : jump false (spot j (c 1) T) (spot j (c 0) T) = 1)
    (young : (spot j (c 0) T).age.on < j.s.U-1)
    (near : |axis (spot j (c 0) T)-axis (spot j (c n) T)| ≤ n)
    (drift : ∀ t, a ≤ t → t ≤ T → T ≤ t+100*j.M.P.upper →
      |axis (spot j (c n) T)-axis (spot j (c n) t)| ≤ 302) : False := by
  have long := L.long
  have sh := L.short
  have aT : a ≤ T := (le_self_add.trans L.startE).trans (le_self_add.trans room)
  have hT : T ∈ Set.Icc a T := ⟨aT,le_rfl⟩
  have rim0 : laneRim n 0 := .inl rfl
  have rim1 : laneRim n 1 := .inr (.inl rfl)
  have rimn : laneRim n n := .inr (.inr (.inr rfl))
  have dist (i : ℕ) (on : laneRim n i) (t) (ht : t ∈ Set.Icc a T) :
      centerDist (spot j (c i) t) = spread j m i := by
    unfold centerDist spread; rw [L.addr i on t ht]
  have d0 := dist 0 rim0 T hT
  have d1 := dist 1 rim1 T hT
  have link := (link_facts _ _ _ (L.first T hT)).1
  have bigz : (100000:ℤ) ≤ j.s.U := by exact_mod_cast big
  have small : (spot j (c 0) T).age.on ≤ 1 := by
    have near := common_on link (by omega) (by omega)
    unfold commonOn layerOn at near
    omega
  have off := delta_liftOn (lift_self (spot j (c 1) T)) (lift_self (spot j (c 0) T))
    (by omega) (by omega)
  have side := abs_le.mp (L.side (i:=0) (by omega))
  rw [zero_add] at side
  simp only [jump,signed,Bool.false_eq_true,ite_false,off,d0,d1] at rear
  have age0 : (spot j (c 0) T).age.on = 0 := by omega
  have step : spread j m 1 = spread j m 0+1 := by omega
  have seat : ∀ i ≤ n, m i = m 0+i*sign r := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih => intro h; rw [L.seat i (by omega),ih (by omega)]; push_cast; ring
  have out : ∀ i ≤ n, spread j m i = spread j m 0+i := by
    intro i hi
    have s1 := seat 1 (by omega)
    have si := seat i hi
    unfold spread at step ⊢
    rw [s1] at step
    rw [si]
    generalize m 0 = x at *
    generalize center j.s = y at *
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at step ⊢ <;>
      rw [abs_eq_max_neg,abs_eq_max_neg] at step <;> rw [abs_eq_max_neg,abs_eq_max_neg] <;>
      push_cast at step ⊢ <;> omega
  refine L.lip_stays big room zero ok mark down fit front out fun t at_ tT ago => ?_
  have dr := abs_le.mp (drift t at_ tT (ago.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) t)))
  have ne := abs_le.mp near
  have e0 : axis (spot j (c 0) T) = 2*(spot j (c 0) T).age.on+spread j m 0 := by
    unfold axis height; rw [d0]
  have en : axis (spot j (c n) t) = 2*(spot j (c n) t).age.on+spread j m n := by
    unfold axis height; rw [dist n rimn t ⟨at_,tT⟩]
  have o := out n le_rfl
  have : (n:ℤ) ≤ 24 := by exact_mod_cast sh
  omega
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Lane.lip_rises
