module

public import Gacs.Paper.Frontier.CrossingClosing
public import Gacs.Paper.Frontier.CallerOrder

/-! §19.7 → §20.2. On a clear passage with a continuing response,
the two-pass hypothesis rules out Wipe everywhere at the effective
Process crossing. The tag is that of the word the closing call writes:
the choice of the three banks. -/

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
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Stage.Pending

/-- With two fed passes and a continuing response, the closing choice is not a Wipe tag. -/
theorem keptTag {z : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)
    (old : z.center.2.1.kind ≠ .vac) (kept : (issued a j z).kind ≠ .vac) (data : Two j o lo hi z)
    (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi) (last : heightAt j o i t + 1 = j.s.process) :
    2 ≤ Caller.chosen a j (j.h (point j o i) t) % 4 := by
  have h := Crossing.closing b data (.inr kept) on date last
  simp only [Crossing.tag,decide_eq_false old,Bool.false_eq_true,↓reduceIte] at h
  exact h

/-- With two fed passes and a vacant centre, the closing choice is the Wipe tag. -/
theorem wipeTag {z : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)
    (gone : z.center.2.1.kind = .vac) (data : Two j o lo hi z)
    (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi) (last : heightAt j o i t + 1 = j.s.process) :
    Caller.chosen a j (j.h (point j o i) t) % 4 = 1 := by
  have h := Crossing.closing b data (.inl gone) on date last
  simp only [Crossing.tag,decide_eq_true gone,↓reduceIte] at h
  exact h

theorem noWipe {z : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)
    (old : z.center.2.1.kind ≠ .vac) (kept : (issued a j z).kind ≠ .vac) (data : Two j o lo hi z) :
    ¬ wipe a j o lo hi := by
  rintro ⟨i,on,c,d,start,stop,act,age,_,bad⟩
  have h := keptTag a j b old kept data on ⟨start.le,act.before.le.trans stop⟩ age
  change Caller.chosen a j (j.h (point j o i) c) % 4 = 1 at bad
  omega

end
end Gacs.Paper.Frontier.WorkBand
