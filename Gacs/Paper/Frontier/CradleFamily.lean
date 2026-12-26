module

public import Gacs.Paper.Frontier.CradleAncestor

/-! §21.12. Every colour displayed by a real member at upper birth descends from a common strip of that colour before the first conversion. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen


theorem family : FamilyGoal := by
  intro g R o b r funds init run near date birth i site d
  have row : cohort r.r r.h o b := (actual R run near date birth).1.1.2.2
  have late := birthLag R funds init near date row
  have prior : 2*r.s.high ≤ b := by
    have : 2 ≤ (1200:Time)*r.s.Q := by
      exact_mod_cast (show 2 ≤ 1200*r.s.Q by have := (stages r.s).1;omega)
    exact (mul_le_mul_of_nonneg_right this zero_le).trans late.le
  have tape := sight R near date prior le_self_add i site
  have owner : Owned r o (pitch r o i) b d :=
    ⟨r.at_stamp funds site row tape.dry prior le_rfl tape.span,rfl⟩
  obtain ⟨y,z,zb,m⟩ := first r owner
  have close : |y-R.x| ≤ 207*Lift21.big (Assembly.receiver.design g).plan R.n := by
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
  exact ⟨y,z,a,u,zb,m,lt_of_le_of_lt (le_self_add.trans fee.le) earlier,
    floor,prior,by rw [mul_assoc]; exact stage,stamp⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

