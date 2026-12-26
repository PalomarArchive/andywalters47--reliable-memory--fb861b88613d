module

public import Gacs.Paper.Frontier.DuetGermExtend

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

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

theorem warmAt (patch : Patch (g:=g) j o (pitch j o i) a w t)
    (poll : (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w)) (left : 700 < i) (right : (i:ℤ)+700 < center j.s)
    (near : Near j.s (pitch j o i) x 700) :
    Warm (g:=g) j x w := by
  have pre := (patch.sc _ near).2.2.1 w ⟨le_self_add.trans patch.start.le,le_rfl⟩
  refine Or.inr ⟨pre,Or.inr ?_⟩
  obtain ⟨r,bound,rfl⟩ := near
  have ok := abs_le.mp bound
  unfold Twelve.center at right
  have site : ((i:ℤ)+r).toNat < j.s.Q := by omega
  have e : pitch j o i + r*j.s.B = pitch j o ((i:ℤ)+r).toNat := by
    unfold pitch Nineteen.place
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ (i:ℤ)+r)]
    ring
  rw [e]
  exact poll _ site

theorem walk (patch : Patch (g:=g) j o (pitch j o i) a w t)
    (poll : (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w)) (left : 700 < i) (right : (i:ℤ)+700 < center j.s)
    (time : v ∈ Set.Icc w t) (hot : Growing (g:=g) j (pitch j o i) v 44) :
    ∃ D τ, Walk (g:=g) j (pitch j o i) D w v 43 τ := by
  let D := decide (addrAt j.A ⟨pitch j o i,v⟩ ≤ center j.s)
  have dir : faces j.s D (addrAt j.A ⟨pitch j o i,v⟩) := by
    unfold faces D
    split
    · simp_all only [decide_eq_true_eq]
    · simp only [decide_eq_true_eq] at *
      omega
  have run (k : ℕ) (bound : k ≤ 43) :
      ∃ σ, Walk (g:=g) j (pitch j o i) D w v k σ := by
    induction k with
    | zero =>
      refine ⟨fun _ => v,fun _ _ => ⟨time.1,le_rfl⟩,?_,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      · simp
      · intro k e
        have := Nat.eq_zero_of_le_zero e
        subst k
        simpa only [Locus.ray,Nat.cast_zero,zero_mul,add_zero,Nat.sub_zero] using hot
      · simpa only [Locus.ray,Nat.cast_zero,zero_mul,add_zero] using dir
    | succ k ih =>
      obtain ⟨σ,r⟩ := ih (by omega)
      exact r.extend patch (fun _ h => warmAt patch poll left right (around _ _ _ h)) time.2 bound
  exact ⟨D,run _ le_rfl⟩

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

