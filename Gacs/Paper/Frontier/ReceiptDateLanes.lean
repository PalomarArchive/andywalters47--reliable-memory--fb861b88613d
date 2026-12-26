module

public import Gacs.Paper.Frontier.ReceiptDateAll

/-! §18.1. Both dwells behind an old stamp follow from actual strip membership at that pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Freshness
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {o : ℤ} {k : Bool} {f : Live.Field} {lo hi beginAt anchor cut start finish : Time}
  {n head pivot : ℕ} {ink : Ribbon.Ink}
  (b : Stretch j o lo hi pivot)
  (path : Passage a j o lo k n start finish head beginAt anchor cut ink)
  (last : cut ≤ hi)
local notation "Src" => ClearLine.indices a j (Post.body j o (!k)) k
local notation "Dst" => ClearLine.indices a j o k
local notation "Stop" => settledBy j.s beginAt

variable (v : Time)
include path

theorem duration : beginAt ≤ cut :=
  le_self_add.trans ((le_self_add.trans path.entered).trans path.till)

include b last

/-- Service before the later prompt window is required only on the two actual
bodies. There is no condition on the global phase at either endpoint. -/
theorem lanes (f : Live.Field) : Route a j Src Dst k f beginAt cut := by
  have length := duration a j path
  have send := asFile a j k path.path.body (le_self_add.trans path.warm) length path.path.last
  have host := homeFile a j b k (le_self_add.trans path.first) length last
  refine asRoute a j k f send host ?_ ?_ (path.credit.choice f) path.hue
  · intro t h
    rcases le_total t Stop with earlier|later
    · exact path.rim t ⟨h.1,earlier⟩
    exact path.path.rim t ⟨later,h.2⟩
  intro t h
  rcases le_total t Stop with earlier|later
  · exact path.tail t ⟨h.1,earlier⟩
  exact path.path.tail t ⟨later,h.2⟩

theorem occupied (atTime : v ∈ Set.Icc beginAt cut) (i : ℤ) (valid : ClearLine.within j.s i) :
    ∃ u, MemberRun j.A (ClearLine.physical j.s Src Dst i) u v ∧ u+2*j.s.high ≤ v := by
  obtain ⟨m,l,on,rfl⟩ := splitPos a j valid
  rw [atPitch a j on l]
  cases l
  · have early : start+2*j.s.high ≤ v := by
      refine le_trans ?_ (path.warm.trans atTime.1)
      unfold EarlyStrip.margin
      gcongr;norm_num
    have line := asFile a j k path.path.body le_rfl (le_self_add.trans early)
      (atTime.2.trans path.path.last)
    exact ⟨start,(line.members m on).run,early⟩
  have early := path.first.trans atTime.1
  have line := homeFile a j b k le_rfl (le_self_add.trans early) (atTime.2.trans last)
  exact ⟨lo,(line.members m on).run,early⟩

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
