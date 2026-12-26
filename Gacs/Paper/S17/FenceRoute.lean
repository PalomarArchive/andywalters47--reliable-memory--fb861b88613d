module

public import Gacs.Paper.S17.FenceEscort

/-! §17.2. The origin, instead of the old age, rules out unsupported depth behind a held lip. -/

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
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- Walk actual Watch-depth links without transporting any
old-age bound. A vertical update keeps the index even at Finish.
Each sibling hop keeps the same origin, even across a false cut. -/
theorem follow (held : border A I o K c b) (loc : x ∈ I) (stop : t ≤ b)
    (enough : c+n*(2*A.M.P.upper) ≤ t)
    (wrong : stray A o x t) (high : n < depthAt A x t j) :
    x+(n:ℤ)*(sign j*A.M.B) ∈ I := by
  induction n generalizing x t with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have begin₀ := w.warm.le.trans (le_self_add.trans (le_self_add.trans enough))
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched w.ground w.strict.watch
      (w.surveyed loc begin₀ stop) wrong.1 (le_add_self.trans begin₀) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have past : c ≤ v := le_self_add.trans due
    have broad : durable (atCell A ⟨x,t⟩) s.U := Or.inr (by omega)
    have idx := (w.toScan.retain wrong.1 kin.1 broad write).1
    have bad : stray A o x v := ⟨kin.1,by unfold Twelve.colony;rw [idx];exact wrong.2⟩
    have other := bad.pair w.width kin edge
    have inside : near A x j ∈ I := by
      by_contra outside
      exact held _ (neighbor_charged f w.room' loc j v).inside outside v
        ⟨past,before.le.trans stop⟩ other
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
        near A x j+(n:ℤ)*(sign j*A.M.B) by
          cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih inside (before.le.trans stop) due other next

/-- High depth on a wrong member is impossible in a narrow
interval with an already protected exterior. The older version
with the cut assumption is preserved as a separate case. -/
theorem capped (gate : pass A I o K a c b) (loc : x ∈ I)
    (enough : c+42*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : stray A o x t) (mem : (atCell A ⟨x,t⟩).kind = .member) (j : Bool) :
    depthAt A x t j ≤ delta := by
  rcases gate with cuts|held
  · exact w.shallow cuts loc enough end' bad mem j
  by_contra! high
  have time : c+(delta:Time)*(2*A.M.P.upper) ≤ t := by
    norm_num [delta,←mul_assoc]
    exact enough
  have hit := w.follow held loc end' time bad high
  have no := w.short _ hit x loc
  rw [add_sub_cancel_left] at no
  cases j <;> simp [sign,abs_mul] at no
end Fence

end
end Gacs.Paper.Seventeen
