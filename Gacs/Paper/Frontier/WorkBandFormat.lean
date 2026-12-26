module

public import Gacs.Paper.Frontier.WorkBandHistory
public import Gacs.Paper.Uniform.LiveSelf

/-! A real past, no assumption about the work tracks, suffices for
the serial self-description used by the upper Initialize instruction.
The final input is the one used by that site's actual reset call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Past
variable {q : Ten.Input (P.floor (n+1)).S} (w : Past P (n+1) i r q.center)

theorem link {x y : Ten.Input (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr x y.center) :
    ∃ g, Caller.upper P n y = Boot.observe (machine v) (Caller.upper P n x) g := by
  let g : Boot.Ports (Caller.upper P n x) := ⟨y.center.1,(Caller.upper P n y).data.side,y.adjacent⟩
  refine ⟨g,?_⟩
  have h := Caller.upperRow same step
  unfold Boot.observe
  dsimp only [g]
  rw [← h]
  rfl

theorem atTick (s : Level) (r : Fin 3) (k : ℕ) (lower : Wave.origin s r ≤ k)
    (higher : k < Wave.origin s r + Eval.span s) :
    (k-s.compute) % Eval.span s = k-Wave.origin s r := by
  have eq : k - s.compute = k - Wave.origin s r + Eval.span s*r.val := by
    rw [Nat.mul_comm]; unfold Wave.origin at lower ⊢;omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

include w
theorem inputs :
    ∃ f : ℕ → Ten.Input (P.floor (n+1)).S, f w.len = q ∧
      ∀ k < w.len, (f k).center = w.row k ∧
        Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr (f k) (f (k+1)).center := by
  let f := fun k => if h : k < w.len then (w.call k h).choose else q
  refine ⟨f,by simp [f],?_⟩
  intro k l
  have e : (f (k+1)).center = w.row (k+1) := by
    rcases (show k+1 ≤ w.len from l).eq_or_lt with a|a
    · rw [a,w.last];simp [f]
    simp only [f,dite_eq_left a]
    exact (w.call _ a).choose_spec.1
  rw [e]
  simp only [f,dite_eq_left l]
  exact (w.call _ l).choose_spec

theorem atReset (same : P.program.rules = (machine v).rules Template.calls)
    (big : 400000000 ≤ (P.lev (n+1)).plan.R)
    (bound : i < (P.lev (n+1)).Q)
    (spot : registeredAt P (n+1) i q.center)
    (age : reading P (n+1) q.center = resetAge (P.lev (n+1)) r) :
    Nonempty (Desk.History v (Caller.upper P n q)) := by
  let s := P.lev (n+1)
  have order := interval s r big
  have extra : Wave.origin s r + 2 * Eval.unit s < Wave.origin s r + Eval.span s :=
    lt_of_le_of_lt le_self_add order.2.1
  have room : 18*s.Q < Eval.unit s := order.2.2.2
  obtain ⟨f,last,step⟩ := w.inputs
  let a := fun k => Caller.upper P n (f k)
  have entry (k : ℕ) (h : k < w.len) : registeredAt P (n+1) i (f k).center := by
    rw [(step _ h).1]; exact w.member _ h
  have ordinal (k : ℕ) (h : k < w.len) : Boot.ordinal (a k) = i := by
    change (P.cell _ (f k).center).2.core.val.addr.val.toNat = i
    rw [(entry k h).2,Int.toNat_natCast]
  have final : Boot.ordinal (Caller.upper P n q) = i := by
    change (P.cell _ q.center).2.core.val.addr.val.toNat = i
    rw [spot.2,Int.toNat_natCast]
  have early (k : ℕ) (l : k < w.len) : Eval.tick (a k) =
      (reading P (n+1) (w.row k) - s.compute) % Eval.span s := by
    rw [← (step k l).1]
    rfl
  refine ⟨{ sample := a
            endAt := w.len
            reached := by dsimp only [a];rw [last]
            prep := ?_
            later := ?_
            paid := ?_
            clean := fun k h => Caller.upper_clean (step _ h).2.1
            active := ?_
            room := fun k _ => reservedLow _ le_rfl
            level := fun _ _ => rfl
            address := fun k l => (ordinal _ l).trans final.symm
            previous := fun k l => link same (step _ l).2 }⟩
  · have u := w.started
    change reading P _ (w.row 1) + 1 = Wave.origin s r + Eval.unit s at u
    change Eval.tick (a 1) < Eval.unit s
    rw [early _ w.two,atTick s r _ (by omega) (by omega)]
    omega
  · intro k lower upper
    have g := w.later _ lower upper
    change Wave.origin s r + Eval.unit s ≤ _ ∧ _ ≤ Wave.origin s r + 2*Eval.unit s at g
    change ¬Eval.tick (a k) < Eval.unit s
    rw [early k upper,atTick s r _ (by omega) (by omega)]
    omega
  · have h := w.paid
    rw [age] at h
    change Wave.origin s r + 2*Eval.unit s + 2 ≤ Wave.origin s r + Eval.unit s + w.len at h
    change i < s.Q at bound
    rw [Boot.atDigit,final]
    omega
  · intro k l
    change (P.cell (n+1) (f k).center).2.kind.live
    rw [(entry k l).1]
    trivial

end Past

end
end Gacs.Paper.Frontier.WorkBand
