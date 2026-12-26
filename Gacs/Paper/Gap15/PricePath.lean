module

public import Gacs.Paper.Gap15.Price

/-! G, §§15.12 and 15.16. Price arbitrary opposing arm mergers at their measured assignment delay. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}
variable {x : ℤ} {u v t : Time} {m i : ℕ} {d : Protocol p}
namespace Boundary

variable {q : ℕ}
namespace Observations

/-- A bound for *every* reset delay in 14.22. The number
of whole healing arms lost to clearing is paid on mutually
disjoint portions of a single ancestry. It is not the total
number of resets occurring anywhere in the history. -/
theorem distance (c : b.Observations) (d : Protocol p) (clock : ClearClock p q)
    (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (loc : inside (b.strip healSpan) x) (e : b.occupiedAt x t)
    (k : belonging A (b.baseHere 0) x t) (time : byTime s (b.time 0) t m) :
    ∃ j : ℕ, b.time 0 + (j:Time)*(q*s.low) ≤ t ∧
      anchor p ⟨x,t⟩ ≤ (b.strip healSpan).l+(j:ℤ)*armLength s := by
  induction m generalizing x t with
  | zero =>
    obtain ⟨i,hi,h,l,_⟩ := e
    have r := c.exit.test i hi
    have live : (atCell A ⟨x,t⟩).kind.live := by rw [k.2]; trivial
    exact False.elim (r.sweep.empty h (b.behind r h l).2 time live)
  | succ m ih =>
    obtain ⟨u,v,r⟩ := c.grant d start loc e k
    have old : ∃ j : ℕ, b.time 0 + (j:Time)*(q*s.low) ≤ v ∧
        anchor p ⟨x-s.B,u⟩ ≤ (b.strip healSpan).l+(j:ℤ)*armLength s := by
      rcases le_or_gt (x-(s.B:ℤ)) (b.strip healSpan).l with w|w
      · exact ⟨0,by simpa using r.initial,by
          simpa using (anchor_bounds p ⟨x-s.B,u⟩).1.trans w⟩
      have a : x-s.B < (b.strip healSpan).r := by have h := loc.2; omega
      obtain ⟨j,y,z⟩ := ih ⟨w,a⟩ (r.whereAt w) r.payer (time.spend (r.birth.trans r.now))
      exact ⟨j,y.trans (le_self_add.trans r.birth),z⟩
    obtain ⟨j,paid,base⟩ := old
    have y : anchor p ⟨x,v⟩ = anchor p ⟨x-s.B,u⟩ := by
      change x-(loadAt p ⟨x,v⟩:ℤ)*s.B = x-s.B-(loadAt p ⟨x-s.B,u⟩:ℤ)*s.B
      rw [r.debit,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega
    have initial := y.le.trans base
    rcases r.price d clock (c.exit.test n le_rfl).low with same|elapsed
    · have u₀ : anchor p ⟨x,t⟩ = anchor p ⟨x,v⟩ := by unfold anchor; rw [same]
      exact ⟨j,paid.trans r.now,u₀.le.trans initial⟩
    refine ⟨j+1,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (add_le_add_left paid _).trans elapsed
    · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (anchor_bounds p ⟨x,t⟩).1.trans
        ((anchor_bounds p ⟨x,v⟩).2.trans (add_le_add_left initial _))

end Observations
end Boundary

end
end Gacs.Paper.Gap15
