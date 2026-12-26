module

public import Gacs.Paper.Time19.PressureOrderedRead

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

variable {a : Time}

theorem changes (h : repeatBit e c t) :
    ∃ i a b, triple e c i a b t ∧ t < a+6*e.j.s.high := by
  obtain ⟨i,u,now,ut,price,prior,⟨a,old,span,first,one⟩,⟨b,early,late,mid,two⟩⟩ := h
  have ub := lt_of_add_lt_add_right (ut.trans_lt late)
  by_cases eq : flag e c i u = flag e c i b
  · exact ⟨i,a,u,⟨old,ub.trans early,first,prior,now,one,eq.trans_ne two⟩,
      price.trans ((add_lt_add_left span _).trans_eq (by ring))⟩
  exact ⟨i,u,b,⟨ub,early,prior,mid,now,eq,two⟩,price.trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩

theorem triple.inward (h : triple e c i a b t) (seed : Seeded) (cap : t ≤ e.stop)
    (clear : steady e c t) (pairs : ∀ u ≤ t, ∀ i k r, stands e c i u → closer e c i k r u → inStep e c i k u) (close : closer e c i k r t) :
    ∃ u v w, triple e c k u v w ∧ w < t ∧ a < u+2*e.j.s.high := by
  have at₁ := h.ab.le.trans h.last.le
  have at₂ := h.last.le
  obtain ⟨u,_,⟨x,sx,lx,rx⟩,price,early,f,_⟩ := copied seed (at₁.trans cap)
    (clear.earlier at₁) h.first (close.back seed clear cap h.top at₁ h.first)
    (fun s _ l => pairs s (l.trans at₁) i k r)
  obtain ⟨v,_,⟨y,sy,ly,ry⟩,_,mid,d,back⟩ := copied seed (at₂.trans cap)
    (clear.earlier at₂) h.mid (close.back seed clear cap h.top at₂ h.mid)
    (fun s _ l => pairs s (l.trans at₂) i k r)
  obtain ⟨w,wt,_,_,top,z,last⟩ := copied seed cap clear h.top close (fun s _ l => pairs s l i k r)
  exact ⟨u,v,w,⟨lx.trans (back a h.ab.le h.start x rx sx),
    ly.trans (last b at₂ h.finish y ry sy),early,mid,top,
    fun eq => h.start (f.trans (eq.trans d.symm)),fun eq => h.finish (d.trans (eq.trans z.symm))⟩,
    wt,price⟩

theorem closer.drift (close : closer e c i k r t) (st : stands e c i t) :
    Pressure.drift e.j.s i = Pressure.drift e.j.s k + 1 := by
  have side := close.1
  have pos := close.2.1
  unfold outward at side
  rw [st.addr] at side
  change (if (!r) then center e.j.s < i.val else i.val < center e.j.s) at side
  unfold Pressure.drift
  cases r <;> simp [sign] at side pos <;> rw [pos] <;>
    grind [abs_of_nonneg,abs_of_nonpos]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
