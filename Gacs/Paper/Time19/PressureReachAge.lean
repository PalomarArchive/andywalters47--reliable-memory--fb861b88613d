module

public import Gacs.Paper.Time19.PressureBirthReach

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

theorem centerAge (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (pairs : pairedAt e c b) (st : stands e c i b) :
    ∃ k : Address e.j.s, k.val = center e.j.s ∧ stands e c k b ∧
      datedAge e c i b ≤ datedAge e c k b ∧ datedAge e c k b ≤ datedAge e c i b + drift e.j.s i := by
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, drift e.j.s i = n → stands e c i b →
      ∃ k : Address e.j.s, k.val = center e.j.s ∧ stands e c k b ∧
        datedAge e c i b ≤ datedAge e c k b ∧ datedAge e c k b ≤ datedAge e c i b + n from
    this _ i rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z h live
    by_cases mid : z.val = center e.j.s
    · exact ⟨z,mid,live,le_rfl,Nat.le_add_right _ _⟩
    obtain ⟨k,r,link⟩ := lineage seed g e c b cap clear z live mid
    have parent := link.2.2.1
    have depth := link.drift live
    obtain ⟨p,atP,st,lo,hi⟩ := ih (drift e.j.s k) (by omega) k rfl parent
    have layer : datedAge e c z b ≤ datedAge e c k b ∧
      datedAge e c k b ≤ datedAge e c z b + 1 := pairs z k r live link
    exact ⟨p,atP,st,layer.1.trans lo,by omega⟩

theorem witnessed (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (mid : i.val = center e.j.s)
    (a : ℕ) (early : a ≤ datedAge e c i b) :
    ∃ u ≤ b, stands e c i u ∧ datedAge e c i u = a := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → stands e c i t → a ≤ datedAge e c i t →
      ∃ u ≤ b, stands e c i u ∧ datedAge e c i u = a from this _ b rfl le_rfl st early
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t stamp upper live enough
    rcases enough.eq_or_lt with eq|lt
    · exact ⟨t,upper,live,eq.symm⟩
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear i t upper live).1
      (upper.trans cap) live.on
    change Follows (atCol e.j c i.val q) (col e.j c i.val t) at read
    have before : q ≤ t := le_self_add.trans lag
    rcases previousKind read (((installed g).present _ _).mp present) live.on with old|born
    · have was : stands e c i q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured read old live.on).1).symm.trans live.addr⟩
      have cost := advance (i:=atCol e.j c i.val q) old
      rw [←(readout read old live.on).2.1] at cost
      exact ih _ (older.trans_eq stamp) q rfl (before.trans upper) was
        (Nat.le_of_lt_succ (lt.trans_le cost))
    rcases birthReach seed (upper.trans cap) (clear.earlier upper) live read born hist with
      ⟨_,zero⟩|⟨off,_⟩
    · omega
    exact (off mid).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
