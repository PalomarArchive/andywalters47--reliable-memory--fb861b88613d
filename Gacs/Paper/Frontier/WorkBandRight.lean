module

public import Gacs.Paper.Frontier.WorkBandVoice
public import Gacs.Paper.Frontier.CallerTwice

/-! §§19.5–7 → 20.2. The two different failed ages needed to
repeat an old word cannot both occur when the correct narrow inputs
were present on at least two passes of this clear body strip. -/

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
open Live.Caller.Ballots
open Stage.Pending

theorem right {z : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)
    (data : Feeds j o lo hi r z) (i : Fin (Binary.width j.s.next))
    (date : t ≤ hi) :
    ¬ failed a j o lo t i.val (Binary.code (issued a j z) i) r := by
  rintro ⟨c,d,q,v,w,wrong⟩
  have atC : c ∈ Set.Icc lo hi :=
    ⟨w.load.below.le,w.load.call.before.le.trans (w.load.bound.trans
      (w.copy.call.before.le.trans (w.copy.bound.trans date)))⟩
  have day : heightAt j o i.val c = pulseAt j.s (some r)-2 := w.load.old
  have on : i.val < j.s.Q := Nat.lt_of_succ_lt (accommodation a j i).2
  have u := (interval j.s r b.room).2.2.2
  have v₀ : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have d₀ : heightAt j o i.val c = Wave.origin j.s r + 3*Eval.unit j.s + 2 + 0 + 2*j.s.Q+1-2 := day
  exact wrong (digit (sized a) b on atC (by omega) (by omega) data i)

theorem exactVote {z : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)
    (data : Two j o lo hi z) (i : Fin (Binary.width j.s.next)) :
    ¬ repeated a j o lo hi i.val (Binary.code (issued a j z) i) := by
  rintro ⟨t,obs,l,r,h,f,g⟩
  rcases data.1 l r h with p|p
  · exact right a j b p i obs.date.2 f
  · exact right a j b p i obs.date.2 g

end
end Gacs.Paper.Frontier.WorkBand
