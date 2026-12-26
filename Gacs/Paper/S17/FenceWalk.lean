module

public import Gacs.Paper.S17.FenceHop

/-! §17.2. The Watch-depth charge at an alien issuing member needs an actual earlier old reading beyond the opening. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed producedAt)
variable {j : Bool} {n m : ℕ} {o : ℤ} {u : Time} {I : Set ℤ}

/-- A bad grant must have a wrong earlier member or an old
nonmember at an exterior station. Keep the station, direction,
residue and real observation date. -/
def outerRead (A : Scene s S D) (I : Set ℤ) (o : ℤ) (j : Bool)
    (u t : Time) (m : ℕ) :=
  ∃ y ∈ I, near A y j ∉ I ∧ ∃ v ∈ Set.Icc u t,
    stray A o (near A y j) v ∧ durable (atCell A ⟨near A y j,v⟩) m

namespace Scan
variable (w : Scan f I a b)
    (probes : ∀ x ∈ I, ∀ j, ∀ v ∈ Set.Icc u t, viewed A (near A x j) v)
    (guard : cleanCuts A I o a b)
include w guard

/-- The consecutive inward readings travel one body per hop.
On a surviving update the read may be nearly two upper dwells
earlier. Charge both the vertical age and the horizontal peer. -/
theorem depth_run (loc : x ∈ I) (start : a+A.M.P.upper ≤ u) (stop : t ≤ b)
    (enough : u+n*(2*A.M.P.upper) ≤ t)
    (checks : ∀ y ∈ I, ∀ j, ∀ v ∈ Set.Icc u t, viewed A (near A y j) v)
    (wrong : stray A o x t) (old : durable (atCell A ⟨x,t⟩) m)
    (high : n < depthAt A x t j) :
    x+(n:ℤ)*(sign j*A.M.B) ∈ I ∨ outerRead A I o j u t (m+2*n) := by
  induction n generalizing x t m with
  | zero => exact Or.inl (by simpa using loc)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have begin₀ : a+A.M.P.upper ≤ t := start.trans (le_self_add.trans (le_self_add.trans enough))
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched w.ground w.strict.watch
      (w.surveyed loc begin₀ stop) wrong.1 (le_add_self.trans begin₀) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have past : u ≤ v := le_self_add.trans due
    obtain ⟨idx,kept⟩ := w.retain wrong.1 kin.1 old write
    have oldWrong : stray A o x v := ⟨kin.1,by unfold Twelve.colony;rw [idx];exact wrong.2⟩
    have left := oldWrong.pair w.width kin edge
    have right := w.next_old loc (start.trans past) (before.le.trans stop) oldWrong kept
      (checks x loc j v ⟨past,before.le⟩) kin edge guard
    by_cases inside : near A x j ∈ I
    · rcases ih inside (before.le.trans stop) due
        (fun y e i z l => checks y e i z ⟨l.1,l.2.trans before.le⟩) left right next with hit|fail
      · left
        rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
            near A x j+(n:ℤ)*(sign j*A.M.B) by
          cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
        exact hit
      obtain ⟨y,l,h,v',time,bad,lag⟩ := fail
      exact Or.inr ⟨y,l,h,v',⟨time.1,time.2.trans before.le⟩,bad,lag.more (by omega)⟩
    exact Or.inr ⟨x,loc,inside,v,⟨past,before.le⟩,left,right.more (by omega)⟩

/-- A donor measuring more than Δ inward has to leave the
opening on a previous reading in the last 42 upper dwells. -/
theorem depth_out (loc : x ∈ I) (start : a+A.M.P.upper ≤ u) (stop : t ≤ b)
    (enough : u+42*A.M.P.upper ≤ t)
    (checks : ∀ y ∈ I, ∀ j, ∀ v ∈ Set.Icc u t, viewed A (near A y j) v)
    (wrong : stray A o x t) (mem : (atCell A ⟨x,t⟩).kind = .member)
    (high : delta < depthAt A x t j) : outerRead A I o j u t 42 := by
  rcases w.depth_run guard (m:=0) loc start stop
    (by simpa only [delta,Nat.cast_ofNat,←mul_assoc,show (21:Time)*2=42 by norm_num] using
      (show u+(delta:Time)*(2*A.M.P.upper) ≤ t from by norm_num [delta,←mul_assoc];exact enough))
    checks wrong (.inl mem) high with gone|exit
  · have bad := w.short _ gone x loc
    rw [add_sub_cancel_left] at bad
    cases j <;> simp [sign,abs_mul] at bad
  exact exit
end Scan

end
end Gacs.Paper.Seventeen
