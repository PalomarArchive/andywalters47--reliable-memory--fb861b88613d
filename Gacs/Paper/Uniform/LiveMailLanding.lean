module

public import Gacs.Paper.Uniform.LiveMailLocal

/-! §§18.1–2. At a destination, a prior-address stamp
cannot replace a current receipt. Empty incoming cells
propagate the clear. Landing always checks the old neighbor. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}

abbrev destination (s : Level) (u : Ten.Input Card) (k : Bool) (f : Field) :=
  sent s .guarded u k true f

theorem clearLand (h : (incoming s u k true f).letter = none)
    (atGoal : ∀ q, u.center.mail k true f = some q → u.center.here.addr = q.target) :
    destination s u k f = none := by
  cases e : u.center.mail k true f with
  | none => simp [destination,sent,edit,move,e,h,before,ordered,Mutation.replace]
  | some q =>
    have l := atGoal _ e
    have y (b : Bool) : before .guarded u.center.here k true (some q) b = true := by
      simp [before,l,show (Reading.guarded == .literal) = false by rfl]
    simp [destination,sent,edit,move,e,h,l,y,ordered,Mutation.replace,
      show before .guarded u.center.here k true none k = true from rfl]

theorem idleLand (h : (incoming s u k true f).letter = none)
    (e : u.center.mail k true f = none) : destination s u k f = none :=
  clearLand h (fun _ a => by rw [e] at a; contradiction)

theorem newLand {q : Stamp} (h : (incoming s u k true f).letter = some q)
    (e : u.center.mail k true f = none)
    (ok : before .guarded u.center.here k true (some q) k = true) :
    destination s u k f = some q := by
  simp [destination,sent,edit,move,e,h,ok,show ∀ a, ordered k none a = true from fun _ => rfl,
    show ordered (!k) none (some q) = true from rfl,
    show ∀ j, before .guarded u.center.here k true none j = true from fun _ => rfl,Mutation.replace]

variable {p q : Stamp} (old : u.center.mail k true f = some p)
    (input : (incoming s u k true f).letter = some q)
    (ok : ordered k (some p) (forward s u k true f) = true)
    (legal : ∀ r, before .guarded u.center.here k true (some p) r = true)
include old ok legal

theorem sameLand (same : (incoming s u k true f).letter = some p) :
    destination s u k f = some p := by
  simp only [destination,sent,edit,move,old,same,ok,legal,Bool.true_or,Bool.not_true,
    Bool.true_and,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> rfl

include input

theorem priorLand (tooEarly : before .guarded u.center.here k true (some q) k = false) :
    destination s u k f = some p := by
  simp [destination,sent,edit,move,old,input,ok,legal,tooEarly,Mutation.replace]

theorem nextLand (ready : before .guarded u.center.here k true (some q) k = true)
    (nearby : ordered (!k) (some p) (some q) = true)
    (yes : ack s u k true f p = true) :
    destination s u k f = some q := by
  simp [destination,sent,edit,move,old,input,ok,legal,ready,nearby,yes,Mutation.replace]

end
end Gacs.Paper.Uniform.Live.Mail
