module

public import Gacs.Paper.Frontier.DuetGermFlip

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

/-- In either orientation the 44 actual inward supports form the
forbidden chain for the terminal member at the leftmost read. -/
theorem shield (patch : Patch (g:=g) j o (pitch j o i) a w t)
    (poll : (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w)) (left : 700 < i) (right : (i:ℤ)+700 < center j.s)
    (row : cohort j.r j.h o t) (time : v ∈ Set.Icc w t)
    (hot : Growing (g:=g) j (pitch j o i) v 44) : False := by
  obtain ⟨D,τ,run⟩ := walk patch poll left right time hot
  let k := baseIdx i D
  let Y := pitch j o k
  have near : i-43 ≤ k ∧ k ≤ i := by unfold k baseIdx; split <;> omega
  have site : k < j.s.Q := by unfold Twelve.center at right;omega
  have scanned (m) (l : m ≤ 120) := patch.sc ((Locus.ray j.s Y true).place m) (by
    refine ⟨(k:ℤ)+m-i,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [Y,Locus.ray,pitch,Nineteen.place,sign,ite_true]
    ring)
  have pre (m : ℕ) (l : m ≤ 43) :=
    patch.sc _ (around j.s (pitch j o i) D (flip D l))
  refine continuity (D:=true) (τ:=fun m => τ (flipIdx D m)) (p:=τ 43) (q:=v) (a:=a)
    site (stamped row site) ⟨?_,patch.start.trans_le (run.days _ le_rfl).1,time.2,
      ?_,patch.span,?_,?_,?_,?_,?_⟩
  · refine ⟨(k:ℤ),rfl,⟨by omega,by omega⟩,?_⟩
    simp only [ite_true]; omega
  · exact (run.lag 43 le_rfl).trans (by norm_num; gcongr; norm_num)
  · exact fun m l => ⟨(scanned m l).1,(scanned m l).2.1⟩
  · exact fun m l => ⟨past run _ (flip D l),(run.days _ (flip D l)).2⟩
  · intro m l
    rw [placeFlip j o i left D l]
    have date := run.days _ (flip D l)
    exact broken (pre _ l).1 (pre _ l).2.1 patch.start ⟨date.1,date.2.trans time.2⟩
      patch.span (warmAt patch poll left right (around _ _ _ (flip D l)))
      (run.present _ (flip D l))
  · intro m l
    dsimp only
    rw [placeFlip j o i left D l,(run.present _ (flip D l)).1]
    decide
  · intro m l u date
    rw [placeFlip j o i left D (show m+1 ≤ 43 from l)]
    exact linkBack run _ l date

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

