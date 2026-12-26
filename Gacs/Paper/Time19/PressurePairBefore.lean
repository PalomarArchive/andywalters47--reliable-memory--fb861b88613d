module

public import Gacs.Paper.Time19.PressureUniformRecord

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

theorem childBefore (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (agree : ∀ t : Time, ⌊t⌋₊ < ⌊b⌋₊ → t ≤ b → ¬atypical e c t) (st : stands e c i b) (close : closer e c i k r b)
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
        (fun t ht => agree t ((Nat.floor_mono ht).trans_lt older) (ht.trans low)) was prev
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

theorem parentBefore (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (agree : ∀ t : Time, ⌊t⌋₊ < ⌊b⌋₊ → t ≤ b → ¬atypical e c t) (st : stands e c i b) (close : closer e c i k r b)
    (prior : earlierPair e c i k r b) : datedAge e c k b ≤ datedAge e c i b + 1 := by
  obtain ⟨q,v,older,endAt,read,same,gap,_,now⟩ := switchView seed cap clear close.2.2.1
  have low := read.1.le.trans endAt
  by_cases old : stands e c i q
  · have prev := close.back seed clear cap st low old
    have layer := prior q older low old prev
    rcases hearTwice seed (low.trans cap) (clear.earlier low) prev.2.2.1 now read.2.2.2 with
      hold|⟨step,ready,u,look,atU,eq⟩
    · rw [datedAge.eq same]
      exact hold.trans_le (layer.2.trans (Nat.add_le_add_right (agesForward seed cap clear old low) _))
    have uq : u ≤ q := le_self_add.trans look.2.1
    have ub := uq.trans low
    by_cases early : stands e c i u
    · have earlier := prev.back seed (clear.earlier low) (low.trans cap) old uq early
      have prevStep := prior u ((Nat.floor_mono uq).trans_lt older) ub early earlier
      rw [datedAge.eq same]
      apply step.trans
      rcases oneMatch seed (low.trans cap) (clear.earlier low)
          (fun t ht => agree t ((Nat.floor_mono ht).trans_lt older) (ht.trans low)) old prev
        (fun s o l => prior s (o.trans older) (l.trans low)) early look.2.1 look.2.2 with a|a
      · exact (ready.parent (clear.earlier low) (low.trans cap) prev old layer a).trans
          (Nat.add_le_add_right (agesForward seed cap clear old low) _)
      rw [←eq]
      exact (atU.parent (clear.earlier ub) (ub.trans cap) earlier early prevStep a).trans
        (Nat.add_le_add_right (agesForward seed cap clear early ub) _)
    have price : v ≤ u+5*e.j.s.high :=
      read.2.1.le.trans ((add_le_add_left look.2.2.le _).trans_eq (by ring))
    exact afterOpening seed cap clear st close ub early endAt price same gap
  have price : v ≤ q+5*e.j.s.high := read.2.1.le.trans (add_le_add_right
    (le_mul_of_one_le_left' (by norm_num)) _)
  exact afterOpening seed cap clear st close low old endAt price same gap

theorem pairBefore : PairBefore := by
  intro seed g e c b cap clear agree i k r st close
  have prev : earlierPair e c i k r b := by
    intro u older early old before
    exact robustPair seed g e c u (early.trans cap) (clear.earlier early)
      (fun t h => agree t ((Nat.floor_mono h).trans_lt older) (h.trans early)) i k r old before
  exact ⟨childBefore seed cap clear agree st close prev,
    parentBefore seed cap clear agree st close prev⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
