module

public import Gacs.Paper.Frontier.HueFirst
public import Gacs.Paper.Frontier.CradleFamily

/-! §§20.6, 21.7, 21.12. A member of any colour is preceded by a complete row of
that colour on its whole colony. Such a row is wider than the padded hole. So
while the strip beyond the padding is clean, no wrong member exists in the
region at all, the hole included. Nothing here reads the germ rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
open Nineteen
variable {p : Design} {δ : ℝ}

/-- `family` for one member at any date before the upper start. The upper birth
is not needed: it only supplied the member. -/
theorem member_row (R : Rise p δ) {o x : ℤ} {b : Time} {d : Bool} :
    let r := lower R
    funded r.s → r.startBirth → inner R o → byStart R b → Owned r o x b d →
    ∃ a u, u < b ∧ 2*r.s.high ≤ a ∧ a+267*r.s.high < u ∧ Voted r o a u d := by
  intro r funds init near date owner
  obtain ⟨y,z,zb,m⟩ := first r owner
  have close : |y-R.x| ≤ 207*Lift21.big p.plan R.n := by
    obtain ⟨k,idx,rfl⟩ := spot m.1.1
    have step : (k:ℤ)*r.s.B ≤ (r.s.next.B:ℤ) := by
      rw [(limits r.s).1]
      exact_mod_cast Nat.mul_le_mul_right _ idx.le
    have lo : 0 ≤ (k:ℤ)*r.s.B := by positivity
    change |o-R.x| ≤ 198*(r.s.next.B:ℤ) at near
    change |o+k*(r.s.B:ℤ)-R.x| ≤ 207*(r.s.next.B:ℤ)
    rw [abs_le] at near ⊢
    omega
  have avail := memberLag R funds init close (zb.trans date) m.1.1.2
  let H := r.s.high
  let M := (r.s.Q:Time)*H
  have pos : 0 < H := (limits r.s).2.2.1.trans_le (limits r.s).2.2.2.1
  have unit : H ≤ M :=
    le_mul_of_one_le_left pos.le (by
      have : 1 ≤ r.s.Q := by have := (stages r.s).1;omega
      exact_mod_cast this)
  have l : 1200*M < z := by rw [mul_assoc] at avail; exact avail
  let t := z-500*M
  have bt : t+500*M = z := tsub_add_cancel_of_le (by (rify at unit pos l ⊢; linarith only [unit,pos,l]))
  let u := t-533*M
  have ut : u+533*M = t := tsub_add_cancel_of_le (by (rify at unit pos l bt ⊢; linarith only [unit,pos,l,bt]))
  let v := t-2*H
  have vt : v+2*H = t := tsub_add_cancel_of_le (by (rify at unit pos l bt ⊢; linarith only [unit,pos,l,bt]))
  let a := max (2*H) (u-5000000*M)
  have floor : 2*H ≤ a := le_max_left _ _
  have stage : a = 2*H ∨ a+5000000*M = u := by
    rcases le_total (u-5000000*M) (2*H) with e|e
    · exact .inl (max_eq_left e)
    right
    rw [show a = u-5000000*M from max_eq_right e]
    exact tsub_add_cancel_of_le ((lt_tsub_iff_left.mp (show 0 < u-5000000*M from
      (by positivity : (0:Time)<2*H).trans_le e)).le.trans' (by simp))
  have prior : a+267*H < u := by
    have q : 2 ≤ (r.s.Q:Time) := by
      exact_mod_cast (show 2 ≤ r.s.Q by have := (stages r.s).1; omega)
    have paid : 2*H ≤ M := mul_le_mul_of_nonneg_right q pos.le
    rcases stage with e|e <;> (rify at pos paid l bt ut e ⊢; linarith only [pos,paid,l,bt,ut,e])
  have past : a ≤ v := by (rify at pos unit ut prior vt ⊢; linarith only [pos,unit,ut,prior,vt])
  have bound : t ≤ z := le_self_add.trans bt.le
  have left : u ≤ a+5000000*M := tsub_le_iff_right.mp (le_max_right _ _)
  have all : z ≤ a+10000000*M := by (rify at pos unit bt ut left ⊢; linarith only [pos,unit,bt,ut,left])
  have room : z+H ≤ t+512*M := by (rify at pos unit bt ⊢; linarith only [pos,unit,bt])
  have fee : u+oldLag r.s r.s.Q = t := by
    rw [show oldLag r.s r.s.Q = 533*M by unfold M H oldLag;ring]
    exact ut
  have safe : z ≤ a+reachSpan r.s := by unfold reachSpan;rw [mul_assoc];exact all
  have earlier : t < z := by (rify at pos unit bt ⊢; linarith only [pos,unit,bt])
  have h := ancestor r funds (sight R near (zb.trans date) (floor.trans past)
    (safe.trans (add_le_add_left past _))) m
    (show v+H < t by (rify at vt pos ⊢;linarith only [vt,pos])) earlier (by rw [mul_assoc];exact room)
  obtain ⟨base,old,same⟩ := h
  have stamp := dated r funds (sight R near (bound.trans (zb.trans date)) floor (bound.trans safe))
    base old prior fee
  rw [same] at stamp
  exact ⟨a,u,(lt_of_le_of_lt (le_self_add.trans fee.le) earlier).trans_le zb,floor,prior,stamp⟩

/-- The two end places of a colony cannot both lie in the padded hole. -/
theorem escapes (R : Rise p δ) {P l h o : ℤ} (near : inner R o)
    (tiny : 3*(h-l) < Lift21.big p.plan R.n) (slim : 4*P ≤ Lift21.big p.plan R.n) :
    ∃ i < (lower R).s.Q, pitch (lower R) o i ∈ beyond R P l h := by
  have size := (stages (lower R).s).1
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = (lower R).s.next.B := by
    exact_mod_cast (limits (lower R).s).1.symm
  change |o-R.x| ≤ 198*(B p.plan.R (R.n+1):ℤ) at near
  change ((lower R).s.Q:ℤ)*(B p.plan.R R.n:ℤ) = (B p.plan.R (R.n+1):ℤ) at ratio
  unfold Lift21.big at tiny slim
  have pos : 0 < (B p.plan.R R.n:ℤ) := by exact_mod_cast (scales_pos p.plan.large R.n).1
  rw [abs_le] at near
  by_cases left : o+P ≤ l
  · refine ⟨0,by omega,?_,.inl ?_⟩
    · change |o+((0:ℕ):ℤ)*(B p.plan.R R.n:ℤ)-R.x| ≤ 240*(B p.plan.R (R.n+1):ℤ)
      rw [abs_le]; push_cast; omega
    change o+((0:ℕ):ℤ)*(B p.plan.R R.n:ℤ)+P ≤ l
    push_cast; omega
  have last : (((lower R).s.Q-1:ℕ):ℤ)*(B p.plan.R R.n:ℤ) =
      (B p.plan.R (R.n+1):ℤ)-(B p.plan.R R.n:ℤ) := by
    rw [Nat.cast_sub (by omega),sub_mul,ratio]; push_cast; ring
  refine ⟨(lower R).s.Q-1,by omega,?_,.inr ?_⟩
  · change |o+(((lower R).s.Q-1:ℕ):ℤ)*(B p.plan.R R.n:ℤ)-R.x| ≤ 240*(B p.plan.R (R.n+1):ℤ)
    rw [last,abs_le]; omega
  change h+P ≤ o+(((lower R).s.Q-1:ℕ):ℤ)*(B p.plan.R R.n:ℤ)
  rw [last]; omega

/-- While the strip beyond the padding has shown only the message colour, every
member of a colony in the inner region has the message colour. -/
theorem no_wrong_member (R : Rise p δ) (funds : funded (lower R).s)
    (init : (lower R).startBirth) {P l h o x : ℤ} {b : Time} {d : Bool}
    (tiny : 3*(h-l) < Lift21.big p.plan R.n) (slim : 4*P ≤ Lift21.big p.plan R.n)
    (near : inner R o) (date : byStart R b)
    (clean : ∀ w ∈ beyond R P l h, ∀ v < b, (lower R).present w v →
      (lower R).hue ((lower R).h w v) = R.m.msg 0)
    (owner : Owned (lower R) o x b d) : d = R.m.msg 0 := by
  obtain ⟨a,u,ub,_,warm,full⟩ := member_row R funds init near date owner
  obtain ⟨i,site,out⟩ := escapes R near tiny slim
  obtain ⟨⟨run,ink⟩,_⟩ := full i site
  have lag : a+(lower R).s.high < u := by
    refine lt_of_le_of_lt ?_ warm
    gcongr
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have live := (run u lag le_rfl).1.live
  have on : (lower R).present (pitch (lower R) o i) u := (p.present _ _).mpr live.1
  exact (ink u lag le_rfl).symm.trans (clean _ out u ub on)

#print axioms no_wrong_member
end
end Gacs.Paper.Frontier.Cradle.Splice
