module

public import Gacs.Paper.Time19.PressureEveryPitch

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

theorem maximalCenter (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (st : stands e c k b) (big : sizeAt e c k b = 5*e.j.s.Q) :
    ∃ u ≤ b, MaxCount e c k u := by
  obtain ⟨f,book⟩ := ok.rules
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → stands e c k t →
      sizeAt e c k t = 5*e.j.s.Q → ∃ u ≤ t, MaxCount e c k u from this _ b rfl le_rfl st big
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t stamp upper live wide
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (ok.clear k t upper live).1
      (upper.trans ok.cap) live.on
    change Follows (atCol e.j c k.val q) (col e.j c k.val t) at read
    have before : q ≤ t := le_self_add.trans lag
    rcases previousKind read (((installed g).present _ _).mp present) live.on with old|born
    · have was : stands e c k q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured read old live.on).1).symm.trans live.addr⟩
      unfold sizeAt at wide
      rw [(readout read old live.on).2.2.1] at wide
      unfold sizeStep at wide
      dsimp only at wide
      split at wide
      · rename_i check
        refine ⟨q,before,⟨⟨mid,was,?_⟩,wide⟩⟩
        exact (congrArg (· + 1) check.2.1.symm).trans check.2.2
      obtain ⟨u,dt,full⟩ := ih _ (older.trans_eq stamp) q rfl (before.trans upper) was wide
      exact ⟨u,dt.trans before,full⟩
    rcases birthReach seed (upper.trans ok.cap) (ok.clear.earlier upper) live read born hist with
      ⟨_,zero⟩|⟨off,_⟩
    · rw [sizeAt,book.width upper live,zero,Stamp.series] at wide
      change 1 = 5*e.j.s.Q at wide
      omega
    exact (off mid).elim

theorem fromMax : FromMax := by
  intro seed g e c b ok i old large
  obtain ⟨k,mid,on,_⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) old
  obtain ⟨f,book⟩ := ok.rules
  have lo := (coveredSize seed ok.cap ok.clear book (ok.paired _ le_rfl) old mid).2
  have hi : sizeAt e c k b ≤ 5*e.j.s.Q :=
    Nat.le_of_lt_succ (col e.j c k.val b).core.val.size.isLt
  exact ⟨k,maximalCenter seed ok mid on (le_antisymm hi (large ▸ lo))⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
