module

public import Gacs.Paper.Frontier.CradleLag

/-! §21.12. The actual capture provides a cohort and a dated lookback. The remaining two cases are for the physical print and an earlier member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Nineteen Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

open Twenty

theorem actual {g : Goal} (R : Rise (Assembly.receiver.design g) g.val)
    (run : Stage.evaluated Assembly.receiver g (lower R))
    (near : inner R o) (date : byStart R b)
    (birth : Ten.birth (level R).M.L (level R).h o b) :
    captures (lower R).r (lower R).h o b ∧
      Nineteen.accepted (lower R).r.tracks (Nineteen.block (lower R).s (lower R).L (lower R).h o b) ∧
      (level R).h o b = fromRow (lower R).r (lower R).h o b := by
  let r := lower R
  have safe : protectedReads r.r r.h :=
    fun _ _ => Nineteen.transparent r.r r.h r.gridline r.ground.regular run.exchange
  have guard : Twenty.guarded r.r r.h o b true := FirstHue.clean R near date b le_rfl le_self_add
  obtain ⟨alive,v,prev,absent⟩ := birth
  have sw : switch (decoded r.r r.h) o b :=
    Or.inr ⟨v,prev,fun e => absent (e ▸ alive)⟩
  exact capture_at_switch r.r r.h r.gridline alive sw
    (read_prior r.r r.h safe guard le_rfl le_self_add)

theorem source : SourceGoal := by
  intro g R o b r funds init run near date birth
  have row : cohort r.r r.h o b := (actual R run near date birth).1.1.2.2
  have avail := birthLag R funds init near date row
  let H := r.s.high
  let M := (r.s.Q:Time)*H
  have pos : 0 < H := (limits r.s).2.2.1.trans_le (limits r.s).2.2.2.1
  have unit : H ≤ M :=
    le_mul_of_one_le_left pos.le (by
      have : 1 ≤ r.s.Q := by have := (stages r.s).1;omega
      exact_mod_cast this)
  have l : 1200*M < b := by rw [mul_assoc] at avail; exact avail
  let t := b-500*M
  have bt : t+500*M = b := tsub_add_cancel_of_le (by (rify at unit pos l ⊢; linarith only [unit,pos,l]))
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
  have bound : t ≤ b := le_self_add.trans bt.le
  have left : u ≤ a+5000000*M := tsub_le_iff_right.mp (le_max_right _ _)
  have all : b ≤ a+10000000*M := by (rify at pos unit bt ut left ⊢; linarith only [pos,unit,bt,ut,left])
  have room : b+H ≤ t+512*M := by (rify at pos unit bt ⊢; linarith only [pos,unit,bt])
  have fee : u+oldLag r.s r.s.Q = t := by
    rw [show oldLag r.s r.s.Q = 533*M by unfold M H oldLag;ring]
    exact ut
  refine ⟨row,a,u,v,t,floor,prior,fee,vt,?_,?_,?_⟩
  · rw [mul_assoc]; exact bt
  · rw [mul_assoc]; exact stage
  exact resolve R funds near date floor prior fee (show v+H < t by (rify at vt pos ⊢; linarith only [vt,pos]))
    past bound (by unfold reachSpan;rw [mul_assoc];exact all) (by rw [mul_assoc];exact room) row

end
end Gacs.Paper.Frontier.Cradle.Splice

