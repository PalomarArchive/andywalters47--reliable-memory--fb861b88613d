module

public import Gacs.Paper.Time19.PressureMaxDeny

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem MaxCount.through (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c u)
    (cap : b ≤ e.stop) : steady e c b := by
  have safe (i : Address e.j.s) :=
    (ok.clear i u le_rfl (everyPitch seed g e c u ok k h i).1).1
  intro i t _ _
  refine ⟨safe i,?_⟩
  intro ex
  have found : ∃ n, leftBy e c n := by
    obtain ⟨n,q,s,p,_,w⟩ := ex
    exact ⟨n,i,n,q,s,p,le_rfl,w⟩
  let m := Nat.find found
  have last : (↑(m+1:ℕ):Time) ≤ b := by
    obtain ⟨n,q,s,p,price,w⟩ := ex
    have early : m ≤ n := Nat.find_min' found ⟨i,n,q,s,p,le_rfl,w⟩
    exact (Nat.cast_le.mpr (Nat.succ_le_succ early)).trans price
  have still : ∀ t : Time, t < (↑(m+1:ℕ):Time) → steady e c t := by
    intro v early j _ _ _
    refine ⟨safe j,?_⟩
    rintro ⟨l,q,s,p,price,w⟩
    have lt : l < m := Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp (price.trans_lt early))
    exact Nat.find_min found lt ⟨j,l,q,s,p,le_rfl,w⟩
  obtain ⟨j,l,z,first,earlier,price,const,eq,st,act,exit,gone⟩ := Nat.find_spec found
  have lm : l = m := le_antisymm (Nat.le_of_succ_le_succ (Nat.cast_le.mp price))
    (Nat.find_min' found ⟨j,l,z,first,earlier,le_rfl,const,eq,st,act,exit,gone⟩)
  subst l
  have span : u < (↑(m+1:ℕ):Time) := by
    by_contra! low
    have full := (everyPitch seed g e c u ok k h j).1
    exact (ok.clear j u le_rfl full).2 ⟨m,z,first,earlier,low,const,eq,st,act,exit,gone⟩
  have present : stands e c j m := by
    refine ⟨?_,?_,Nat.cast_le.mpr first⟩ <;> unfold col Stage.data
    · rw [←eq]; exact st.1
    · rw [←eq]; exact st.2
  obtain ⟨v,low,late,old,dead⟩ :=
    recentDeath seed (last.trans cap) (safe j) present fun h => gone h.mark
  exact h.deny seed ok (span.le.trans late.le)
    (ordered seed ((low.le.trans last).trans cap) (still v low)) old dead

theorem throughMax : ThroughMax := by
  intro seed g e c u ok k h b before cap
  have clear := h.through seed ok cap
  exact ⟨ordered seed cap clear,fun i =>
    clear.stay seed cap (everyPitch seed g e c u ok k h i).1 before le_rfl⟩

theorem fullRetained : FullRetained := by
  intro seed g e c u ok i old wide b dt cap
  obtain ⟨k,q,prior,h⟩ := fromMax seed g e c u ok i old wide
  obtain ⟨now,all⟩ := throughMax seed g e c q (ok.before prior) k h b (prior.trans dt) cap
  obtain ⟨f,book⟩ := now.rules
  obtain ⟨core,large⟩ := coveredSize seed ok.cap ok.clear (book.before dt)
    (ok.paired u le_rfl) old h.mid
  exact ⟨now,all,k,h.mid,le_antisymm (Nat.le_of_lt_succ (col e.j c k.val b).core.val.size.isLt)
    (wide.ge.trans (large.trans (centerMonotone seed cap now.clear book h.mid core dt)))⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
