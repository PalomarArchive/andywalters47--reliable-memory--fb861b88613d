module

public import Gacs.Paper.Frontier.DuetLag

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

theorem heritage : Heritage := by
  intro g r e init arc
  let b := e.u
  have funds : funded r.s := affordable ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans
    (Assembly.receiver.large g))
  have row : cohort r.r r.h e.x b := e.before.1.2.2
  have avail := lag e init arc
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
  refine ⟨a,u,v,t,floor,prior,fee,vt,?_,?_,?_⟩
  · rw [mul_assoc]; exact bt
  · rw [mul_assoc]; exact stage
  obtain ⟨i,on,dry⟩ := arc.far
  have search : Search r.s r.L r.h (Nineteen.place r.s e.x i) v b :=
    ⟨dry,floor.trans past,by
      have endAt : b ≤ a+reachSpan r.s := by unfold reachSpan;rw [mul_assoc];exact all
      exact endAt.trans (add_le_add_left past _)⟩
  obtain ⟨z,_,_,_,_,old|new⟩ := Cradle.Splice.fork r funds on row search
    (show v+H < t by (rify at vt pos ⊢;linarith only [vt,pos])) bound
    (by rw [mul_assoc];exact room)
  · obtain ⟨w,when,mem⟩ := old
    exact .inl ⟨_,w,when,mem⟩
  have clear : t+3*H ≤ b := by rify at unit pos bt ⊢; linarith only [unit,pos,bt]
  have time : b ≤ t+reachSpan r.s := by
    have endAt : b ≤ a+reachSpan r.s := by unfold reachSpan;rw [mul_assoc];exact all
    exact endAt.trans (add_le_add_left (past.trans (le_self_add.trans vt.le)) _)
  have cover : Cradle.Splice.Survey r e.x a t :=
    fun k site => ⟨arc.strip t clear time k site,floor,
      bound.trans (by unfold reachSpan;rw [mul_assoc];exact all)⟩
  exact .inr ⟨_,Cradle.Splice.dated r funds cover new.2.2.1 new.2.2.2 prior fee⟩

#print axioms heritage


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

