module

public import Gacs.Paper.Frontier.HueFullRow
public import Gacs.Paper.Frontier.HueReturn
public import Gacs.Paper.Frontier.HueContact
public import Gacs.Paper.Frontier.HueSweep

/-! §§14.13–16, 16.4, 21.12. An arm or a member which may still send leads back to a full row of its body, at one of finitely many dates.
Before 6000Q upper dwells there is no arm and no member yet. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {g : Goal} (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val) {o x : ℤ} {v t : Time} {d : Bool}

/-- A cell of last age is old at every earlier date of the clean stretch. -/
theorem ripe_old {j : MachineStage g} {a : Time} (dry : Dry (g:=g) j o v) (floor : 2*j.s.high ≤ a) (span : v ≤ a+reachSpan j.s)
    {k : ℕ} (on : k < j.s.Q) (ripe : Ripe j o (pitch j o k) v) :
    ∀ q, a+j.s.high < q → q ≤ v → Mature (atCell j.A ⟨pitch j o k,q⟩) (lossJ j.s) := by
  have tape : Search j.s j.L j.h (pitch j o k) a v := ⟨dry _ le_rfl k on,floor,span⟩
  have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground tape.dry tape.old tape.span (pitch j o k) (by simp)
  have row := rewind (j.table (Sprout.funds j)) j.orders col
    (fun q h => j.see tape (x:=pitch j o k) (by simp) h.1 h.2) span ripe.2.2.2 ripe.mature
    (by unfold lossJ budgetJ; rw [show attribUnits = 846302829 by decide]; omega) le_rfl le_rfl
  exact fun q aq qv => (row q aq qv).1

theorem start_late (up : (lower R).s.n ≠ 0) :
    8*(lower R).s.high ≤ (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) := by
  change 8*(Eleven.upper (Assembly.receiver.design g).plan.R R.n:Time) ≤ _
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show R.n ≠ 0 from up)
  have : 8*Eleven.upper (Assembly.receiver.design g).plan.R R.n ≤ SelfOrg.start (Assembly.receiver.design g).plan R.n := by
    rw [eq,start_next]
    norm_num [C₂,Twelve.span₀]; omega
  exact_mod_cast this

/-- No arm and no member stands early. -/
theorem none_early (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth) (up : (lower R).s.n ≠ 0)
    (near : |o-R.x| ≤ 5355*Lift21.big (Assembly.receiver.design g).plan R.n) (date : byStart R v)
    (early : v ≤ 6000*(((lower R).s.Q:Time)*(lower R).s.high)) : ¬Own (lower R) o x v := by
  intro own
  let j := lower R
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  let T := (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time)
  have ratio : (j.s.Q:ℤ)*j.s.B = Lift21.big (Assembly.receiver.design g).plan R.n := by
    exact_mod_cast (limits j.s).1.symm
  have b0 : 0 ≤ (Lift21.big (Assembly.receiver.design g).plan R.n:ℤ) := by positivity
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 1000*H ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1000 ≤ j.s.Q by have := reach_modulus j.s;omega)) zero_le
  have T8 : 8*H ≤ T := start_late R up
  have size := WorkBand.Cycle.Shelter.Duet.FirstInk.Spine.Passage.Chain.Seen.sizes j.s (Ridge.Sprout.funds j)
  have quiet (y : ℤ) (hy : |y-o| ≤ 4*((j.s.Q:ℤ)*j.s.B)) (q : Time) (qT : q ≤ T) (on : j.present y q) :
      (j.data y q).kind = .germ ∧ (j.data y q).core.val.age.val ≤ 3000 ∨ (j.data y q).kind = .latent := by
    by_cases lat : (j.data y q).kind = .latent
    · exact .inr lat
    have st := (stillFar R big init (y:=y) (by
      rw [ratio] at hy
      have := abs_sub_le y o R.x; omega)).2 y (by simp) q qT on ⟨(((Assembly.receiver.design g).present _ _).mp on),lat⟩
    exact .inl ⟨st.1,st.2.2.1⟩
  have spread (y : ℤ) (q : Time) (h : Own j o y q) : |y-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := by
    have n := (j.data y q).core.val.addr.property
    have e := h.2
    generalize (j.data y q).core.val.addr.val = i at e n
    change i ∈ Set.Ico (-(2*(j.s.Q:ℤ))) (3*(j.s.Q:ℤ)) at n
    rw [Set.mem_Ico] at n
    have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    rw [show y-o = i*j.s.B by rw [←e]; ring,abs_mul,abs_of_pos b0,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ b0.le
    rw [abs_le]
    omega
  have soft (y : ℤ) (q : Time) (qT : q ≤ T) (h : Own j o y q) : False := by
    rcases quiet y (spread y q h) q qT h.on with k|k
    · exact h.1.2 k.1
    exact h.1.1.2 k
  rcases le_or_gt v T with e|l
  · exact soft x v e own
  let a := T-H
  have aT : a+H = T := tsub_add_cancel_of_le ((le_mul_of_one_le_left zero_le (by norm_num)).trans T8)
  have Ha : H < a := by
    rify at aT T8 pos ⊢; linarith only [aT,T8,pos]
  obtain ⟨y,c,ac,cv,_,fin⟩ := own_trace (r:=j) (k:=False) (a:=a) (S:={y | |y-o| ≤ 4*((j.s.Q:ℤ)*j.s.B)}) (V:=v) up Ha
    (by
      intro y hy q qv
      refine strip_guard R ?_ date q qv
      change |y-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) at hy
      rw [ratio] at hy
      have := abs_sub_le y o R.x; omega)
    (fun y q _ _ h => spread y q h.1) le_rfl (le_self_add.trans (aT.le.trans l.le)) ⟨own,fun h => h.elim⟩ rfl
  change a < c+H at ac
  rcases fin with ⟨soon,k⟩|⟨ripe,m,cm,mv,_,mem⟩
  · change c < a+H at soon
    exact soft y c (soon.le.trans aT.le) k.1
  obtain ⟨k,on,rfl⟩ := spot mem
  have here : |pitch j o k-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := by
    have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    have := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ j.s.Q by exact_mod_cast on.le) b0.le
    have pos' : 0 ≤ (k:ℤ)*j.s.B := by positivity
    change |o+(k:ℤ)*j.s.B-o| ≤ _
    rw [add_sub_cancel_left,abs_of_nonneg pos']
    linarith
  have dry : Dry (g:=g) j o c := fun q qc => dryFar R (by omega) date q (qc.trans cv)
  have old (q : Time) (qT : q ≤ T) (stock : Mature (atCell j.A ⟨pitch j o k,q⟩) (lossJ j.s)) : False := by
    have live : (j.data (pitch j o k) q).kind.live := stock.live
    rcases quiet _ here q qT (((Assembly.receiver.design g).present _ _).mpr live.1) with e|e
    swap
    · exact live.2 e
    have age := stock.age
    change j.s.U-1 ≤ (j.data (pitch j o k) q).core.val.age.val+lossJ j.s at age
    unfold lossJ budgetJ at age
    rw [show attribUnits = 846302829 by decide] at age
    have small : delta ≤ 100000 := by decide
    have huge : 1000 ≤ j.s.Q := by have := reach_modulus j.s; omega
    omega
  rcases le_or_gt c T with e|l'
  · refine old c e ⟨ripe.1,ripe.2.1,ripe.mature.age.trans (by omega)⟩
  refine old T le_rfl (ripe_old dry (a:=2*H) le_rfl ?_ on ripe T ?_ l'.le)
  · unfold reachSpan
    rw [mul_assoc]
    change c ≤ 2*H+10000000*M
    change v ≤ 6000*M at early
    rify at early cv pos ⊢; linarith only [early,cv,pos,NNReal.coe_nonneg M]
  change 2*H+H < T
  rify at T8 pos ⊢; linarith only [T8,pos]

/-- A full row at one of the dates, with a rope from x to a place of it. The home lies near x. -/
def OnRow (t : Time) (d : Bool) (x : ℤ) (v : Time) (i : ℕ) (o : ℤ) : Prop :=
  i < 2^28 ∧ (lower R).s.high ≤ rowDate (lower R) t i ∧ rowDate (lower R) t i ≤ v ∧ FullRow (lower R) o (rowDate (lower R) t i) ∧
    |x-o| ≤ 4*(((lower R).s.Q:ℤ)*(lower R).s.B) ∧
    ∃ k < (lower R).s.Q, Trace (Rope (lower R) d o) (lower R).s.B x v (pitch (lower R) o k) (rowDate (lower R) t i)

theorem clean_spot {z : ℤ} {u : Time} (near : |z-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n) (date : byStart R v)
    (hu : u ≤ v+3*(lower R).s.high) : (lower R).h z u ∉ (lower R).L.L.bad := by
  have N0 : 0 < (((lower R).s.next.B:ℕ):ℤ) := by exact_mod_cast (limits (lower R).s.next).2.1
  change |z-R.x| ≤ 5370*((lower R).s.next.B:ℤ) at near
  have inside : Lift21.left (Assembly.receiver.design g).plan R.n R.x ≤ z ∧ z < Lift21.right (Assembly.receiver.design g).plan R.n R.x := by
    rw [abs_le] at near
    change R.x-Lift21.guard*((lower R).s.next.B:ℤ) ≤ z ∧ z < R.x+(Lift21.guard+2:ℤ)*(lower R).s.next.B
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  have low : Eleven.upper (Assembly.receiver.design g).plan.R R.n ≤ Eleven.upper (Assembly.receiver.design g).plan.R (R.n+1) :=
    Nat.le_mul_of_pos_right _ (by have := large_factors (Assembly.receiver.design g).plan.large R.n; omega)
  have last : u ≤ Lift21.endDate (Assembly.receiver.design g).plan R.n := by
    simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact hu.trans (add_le_add date (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr low) zero_le))
  intro bad
  apply R.localInput.clean z inside.1 inside.2 u last _
  · rw [←R.localInput.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (Lift21.endDate (Assembly.receiver.design g).plan R.n:Time) <
    Lift21.Ysize (Assembly.receiver.design g).plan R.n*(Eleven.upper (Assembly.receiver.design g).plan.R R.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero (Assembly.receiver.design g).plan R.n).trans_le le_add_self

set_option exponentiation.threshold 6000 in
theorem quick : (2^60:ℕ) ≤ (lower R).s.Q := (Nat.pow_le_pow_right (by decide) (by decide : 60 ≤ 400)).trans (wideQ R).2

theorem solid_on_row (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth) (up : (lower R).s.n ≠ 0)
    (near : |x-R.x| ≤ 5351*Lift21.big (Assembly.receiver.design g).plan R.n) (date : byStart R v)
    (tv : t ≤ v) (vt : v ≤ t+2*(((lower R).s.Q:Time)*(lower R).s.high))
    (solid : Kind.solid ((lower R).data x v).kind)
    (cap : ((lower R).data x v).kind = .member ∨ ((lower R).data x v).core.val.age.val ≤ Gap15.stopAt (lower R).s)
    (ink : (lower R).hue ((lower R).h x v) = d) :
    ∃ i o, OnRow R t d x v i o ∧ |x-o| ≤ 3*(((lower R).s.Q:ℤ)*(lower R).s.B) := by
  let j := lower R
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  let o := x-(j.data x v).core.val.addr.val*j.s.B
  have own : Own j o x v := ⟨solid,rfl⟩
  have ratio : (j.s.Q:ℤ)*j.s.B = Lift21.big (Assembly.receiver.design g).plan R.n := by
    exact_mod_cast (limits j.s).1.symm
  have ratio' : (j.s.Q:ℤ)*j.s.B = j.s.next.B := ratio
  have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have N0 : 0 < (j.s.next.B:ℤ) := by exact_mod_cast (limits j.s.next).2.1
  have big0 : 0 ≤ (Lift21.big (Assembly.receiver.design g).plan R.n:ℤ) := by positivity
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have now : resident j.r j.h o ⟨x,v⟩ := ⟨solid.1,solid.2,(sub_add_cancel _ _).symm⟩
  have dist : |x-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := (onGrid now).2
  have dist3 : |x-o| ≤ 3*((j.s.Q:ℤ)*j.s.B) := by
    have n := (j.data x v).core.val.addr.property
    change |x-(x-(j.data x v).core.val.addr.val*j.s.B)| ≤ _
    rw [sub_sub_cancel]
    generalize (j.data x v).core.val.addr.val = i at n
    change i ∈ Set.Ico (-(2*(j.s.Q:ℤ))) (3*(j.s.Q:ℤ)) at n
    rw [Set.mem_Ico] at n
    rw [abs_mul,abs_of_pos b0,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ b0.le
    rw [abs_le]
    omega
  have homeNear : |o-R.x| ≤ 5355*Lift21.big (Assembly.receiver.design g).plan R.n := by
    rw [ratio] at dist
    have := abs_sub_le o x R.x
    rw [abs_sub_comm o x] at this
    omega
  have finish {y : ℤ} {q : Time} (vq : v ≤ q+5000*M) (qv : q ≤ v) (X : Trace (Rope j d o) j.s.B x v y q) (mem : belonging j.A o y q) :
      ∃ i o, OnRow R t d x v i o ∧ |x-o| ≤ 3*((j.s.Q:ℤ)*j.s.B) := by
    have dq : byStart R q := qv.trans date
    obtain ⟨i,small,Hs,sq,row,k,on,Y⟩ := to_row (j:=j) (t:=t) (quick R) up init
      (fun w wq => dryFar R (by omega) dq w wq)
      (by
        intro z hz u _ hu
        change u ≤ q+3*H at hu
        have e : (Lift21.big (Assembly.receiver.design g).plan R.n:ℤ) = j.s.next.B := ratio.symm.trans ratio'
        have hz' := Ten.in_I.mp hz
        refine clean_spot R ?_ dq hu
        rw [e] at homeNear ⊢
        rw [abs_le] at homeNear ⊢
        simp at hz'
        omega)
      mem X.last.1.1.2
      (by change t ≤ q+6000*M; rify at tv vq ⊢; linarith only [tv,vq,NNReal.coe_nonneg M])
      (qv.trans vt)
    exact ⟨i,o,⟨small,Hs,(le_self_add.trans sq).trans qv,row,dist,k,on,X.append Y⟩,dist3⟩
  by_cases mem : (j.data x v).kind = .member
  · exact finish le_self_add le_rfl (.stay le_rfl fun q h => by
      obtain rfl := le_antisymm h.2 h.1
      exact ⟨⟨⟨own.on,ink⟩,own.grid⟩,dist⟩) ⟨own.2,mem⟩
  have late : 5000*M ≤ v := by
    by_contra! e
    refine none_early R big init up homeNear date (e.le.trans ?_) own
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have cut : v-5000*M+5000*M = v := tsub_add_cancel_of_le late
  obtain ⟨y,q,aq,qv,X,res,mem'⟩ := sender_rooted (j:=j) (a:=v-5000*M) (b:=v) up (by have h : 2^60 ≤ j.s.Q := quick R; omega) (Ridge.Sprout.funds j)
    (by
      intro z hz u _ hu
      have e : (Lift21.big (Assembly.receiver.design g).plan R.n:ℤ) = j.s.next.B := ratio.symm.trans ratio'
      refine clean_spot R ?_ date hu
      rw [e] at homeNear ⊢
      rw [abs_le] at homeNear ⊢
      change 10*o-11*(j.s.next.B:ℤ) ≤ 10*z ∧ 10*z < 10*o+21*(j.s.next.B:ℤ) at hz
      omega)
    (by
      intro z u hz q qv
      have h := (onGrid hz).2
      refine strip_guard R ?_ date q qv
      rw [ratio] at h
      have := abs_sub_le z o R.x; omega)
    now (cap.resolve_left mem) (by
      refine le_trans (le_of_eq ?_) cut.le
      unfold M
      push_cast
      ring) le_rfl ink
  refine finish ?_ qv X ⟨?_,mem'⟩
  · rw [←cut]; exact add_le_add_left aq _
  have e : y = o+(headAt j.r j.h ⟨y,q⟩).addr.val*(j.s.B:ℤ) := res.2.2
  change y-(headAt j.r j.h ⟨y,q⟩).addr.val*(j.s.B:ℤ) = o
  linarith

#print axioms none_early
#print axioms solid_on_row
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
