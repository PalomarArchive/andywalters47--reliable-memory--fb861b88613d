module

public import Gacs.Paper.Time19.PressureHearTwice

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

theorem robustChild (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (agree : ∀ t ≤ b, ¬atypical e c t) (st : stands e c i b) (close : closer e c i k r b)
    (prior : earlierPair e c i k r b) : datedAge e c i b ≤ datedAge e c k b := by
  obtain ⟨q,v,older,endAt,read,same,_,hist,now⟩ := switchView seed cap clear st
  have low := read.1.le.trans endAt
  rw [datedAge.eq same]
  rcases previousKind read.2.2.2 (((installed g).present _ _).mp read.2.2.1) now.on with old|lat
  · have was : stands e c i q := hist.stood now ⟨old,
      (congrArg Subtype.val (captured read.2.2.2 old now.on).1).symm.trans now.addr⟩
    have prev := close.back seed clear cap st low was
    have layer := prior q older low was prev
    rcases hearTwice seed (low.trans cap) (clear.earlier low) was now read.2.2.2 with hold|
      ⟨step,ready,u,look,atU,eq⟩
    · exact hold.trans_le (layer.1.trans (agesForward seed cap clear prev.2.2.1 low))
    have uq : u ≤ q := le_self_add.trans look.2.1
    have ub := uq.trans low
    have earlier := prev.back seed (clear.earlier low) (low.trans cap) was uq look.1
    have prevStep := prior u ((Nat.floor_mono uq).trans_lt older) ub look.1 earlier
    apply step.trans
    rcases oneMatch seed (low.trans cap) (clear.earlier low)
        (fun t ht => agree t (ht.trans low)) was prev
        (fun s o l => prior s (o.trans older) (l.trans low)) look.1 look.2.1 look.2.2 with a|a
    · exact (ready.child (clear.earlier low) (low.trans cap) prev was layer a).trans
        (agesForward seed cap clear prev.2.2.1 low)
    rw [←eq]
    exact (atU.child (clear.earlier ub) (ub.trans cap) earlier look.1 prevStep a).trans
      (agesForward seed cap clear earlier.2.2.1 ub)
  obtain ⟨a,d,source,own,age⟩ := donorAge seed (endAt.trans cap) (clear.earlier endAt)
    now read.2.2.2 lat hist (st.offAt close)
  obtain ⟨rfl,rfl⟩ := close.forced (source.carry seed endAt cap clear now st)
  exact age.trans_le (agesForward seed cap clear own low)

theorem afterOpening (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (close : closer e c i k r b) (time : t ≤ b) (absent : ¬stands e c i t)
    (endAt : q ≤ b) (fresh : q ≤ t+5*e.j.s.high)
    (same : e.j.h (body e.j c k.val) b = e.j.h (body e.j c k.val) q)
    (gap : ∀ u ∈ Set.Icc q b, e.j.h (body e.j c k.val) u = e.j.h (body e.j c k.val) b) :
    datedAge e c k b ≤ datedAge e c i b + 1 := by
  obtain ⟨u,du,early,atU,age⟩ := birthClock seed g e c b cap clear i k r st close t time absent
  rcases le_total q u with later|earlier
  · rw [←datedAge.eq (gap _ ⟨later,du⟩)]
    exact age.trans (Nat.le_succ _)
  have span : q ≤ u+25*e.j.s.high := by
    refine fresh.trans ((add_le_add_left early.le _).trans ?_)
    rw [show u+e.j.s.high+5*e.j.s.high = u+6*e.j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [datedAge.eq same]
  exact (shortMarch seed g e c q (endAt.trans cap) (clear.earlier endAt) k u earlier atU span).trans
    (Nat.add_le_add_right age _)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
