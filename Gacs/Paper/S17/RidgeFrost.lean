module

public import Gacs.Paper.S17.RidgeJoined
public import Gacs.Paper.S17.Locate
public import Gacs.Paper.S17.Pending

/-! §17.2. A matched but unjoined neighbor charges the marked branch of Freeze. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
open Locus
variable {X Y : ℕ → Marked s} {a b : ℕ → ℤ} {r : Bool} {k n i l N : ℕ}

/-- Every observation of a matched neighbor still outside the time
tolerance sets a nonzero pin, even when the other port is blind. -/
theorem sets {u : Ten.Input (Marked s)} {z : Counter coolTime}
    (m : Matched u.center.toCell (u.side r).toCell r)
    (gap : ¬siblings u.center.toCell (u.side r).toCell r) :
    (exposedPulse u z).pin.val ≠ 0 := by
  have test : discrepancy (rows u) r :=
    ⟨(member_exposed _ r m.this.1).mpr ⟨fun c => gap c.2,not_end m⟩,
      fun c => gap (time_link m c)⟩
  unfold exposedPulse emit
  split_ifs <;> simp [freshPulse,mark,sign]
  all_goals cases r <;> contradiction

/-- On the actual port, a missing observation also counts as exposure.
Only the matched physical pair is assumed. -/
theorem marked {x : ℤ} {v t : Time} {c : S → Bool}
    (p : MemberUpdates A c) (call : PhysicalRead A x v t) (live : member A x t)
    (m : Matched (A.F (A.h x v)).toCell (A.F (A.h (Gap15.near A x r) v)).toCell r)
    (gap : ¬siblings (A.F (A.h x v)).toCell (A.F (A.h (Gap15.near A x r) v)).toCell r) :
    (A.F (A.h x t)).frozen.val ≠ 0 := by
  have new : (A.F (A.h x t)).kind.live := by rw [show (A.F (A.h x t)).kind = .member from live]; trivial
  obtain ⟨z,_,eq,_⟩ := p.assign _ _ _ call.called m.this.1 new
  rw [eq]
  apply propped_pin
  by_cases a : (localMarked A c (atTime A.h v) x).adjacent r
  · have side := (location A.M.L A.F (w:=atTime A.h v) (B:=A.M.B) (j:=r) (x:=x) a).2.2
    have right : ((localMarked A c (atTime A.h v) x).side r).toCell =
        (A.F (A.h (Gap15.near A x r) v)).toCell := congrArg (fun y => y.toCell) side
    apply sets (r:=r)
    · rw [right]
      exact m
    rw [right]
    exact gap
  exact exposure_sets _ _ m.this.1 (not_end m) a

/-- A cold age change must spend the last March count. -/
theorem paid {x y z : Marked s} {c : Counter p₁} (p : ClockAction x y z r c)
    (cold : x.frozen.val = 0) : c.val = 1 := by
  cases p with
  | sync _ _ e _ l _ =>
    have active := sync_mark l
    rw [e] at active
    exact False.elim (active cold)
  | march t _ _ _ due _ => exact ((Thirteen.moves _ _).mp due).1
  | finish _ _ _ due => exact due

/-- An expiring clock had at most three counts on any old date
used by the same read, because at most two grid events intervened. -/
theorem short {C : ℕ → Counter p₁}
    (back : ∀ k < n, smallDebt (X k) (X (k+1)) (C k) (C (k+1)))
    (at₀ : i ≤ n) (due : (C i).val = 1) (free : (X i).frozen.val = 0)
    (d : k ≤ i) (d' : i ≤ k+2) : (C k).val ≤ 3 := by
  by_cases same : k = i
  · rw [same,due]
    decide
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have first₀ := back j at₀ (by omega) free
  by_cases prev : k = j
  · rw [prev]
    omega
  have before : k+1 = j := by omega
  subst j
  have e := (back k (by omega) (by omega) first₀.2).1
  omega

end Seam

end
end Gacs.Paper.Seventeen
