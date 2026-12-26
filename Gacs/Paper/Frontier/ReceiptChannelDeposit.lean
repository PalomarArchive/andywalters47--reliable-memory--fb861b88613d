module

public import Gacs.Paper.Frontier.ReceiptChannelSight

/-! §18.1, §19.3. Compare physical write, fence and stored crossing. An arm can only move or keep. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {s : Level} {r : Line} {f : Live.Field} {i h y : ℤ} {c : Ten.Input Card}
  {p b : Token} {x : Lane}

theorem sources {d l : Bool} {z : Live.Stamp}
    (new : Live.sent s .guarded c d l f = some z) :
    copyOrKeep s c d l f z ∨
    (l = false ∧ c.center.here.member = true ∧ Live.issued c.center.here f = z) := by
  by_cases mem : c.center.here.member = true
  · exact (originStep new).imp_right (fun h => ⟨h.1,mem,h.2⟩)
  refine .inl (coastSource ?_)
  cases l
  · have no : Live.post s .guarded c d f = none := by simp [Live.post,Bool.eq_false_iff.mpr mem]
    simp only [Live.sent,Live.edit,Bool.not_false,↓reduceIte,no,Option.getD_none] at new
    exact new
  exact new

section
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} 
   {lo hi w u t : Time} 
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
variable (path : Survey a j r f lo hi) (on : r.inside j.s i)
  (low : lo ≤ u) (high : t ≤ hi) (d : PhysicalRead j.A (r.site i) u t)
include path on low high d

theorem allowed (ok : Valid a j r f u) (credit : f = .age → Permit a j r f lo hi) :
    let c := sight a j (r.site i) u
    needsAge f (r.land j.s i) c.center.here = true →
    ∀ z, Live.sent j.s .guarded c r.k (r.land j.s i) f = some z → ageBound j.s c.center.here z := by
  intro c test z hit
  have gate : f = .age ∧ r.land j.s i = false ∧ c.center.here.member = true := by
    unfold needsAge at test
    split at test
    · exact ⟨rfl,by assumption,test⟩
    contradiction
  have v := viewed path on low high d ok
  have pos := (rearPlace on (v.body.mp gate.2.2) gate.2.1).2
  have age : c.center.here.age = ageAt j (r.site i) u := (Channel.here path on low high d).2.2.2.1
  have fits {y : ℤ} (small : y < r.q j.s)
      (old : Channel.write r j.s (turn i) (Channel.row a j r f u y) = some z) :
      ageBound j.s c.center.here z := by
    obtain ⟨b,knew,rfl⟩ := Option.map_eq_some_iff.mp old
    have paid := credit gate.1 i on.1 pos u t low high d y (ok.info knew).1.1 small b knew
    unfold ageBound
    rw [age]
    exact paid
  rcases Channel.sources hit with (old | ⟨src,_⟩) | ⟨_,_,made⟩
  · exact fits pos (v.center.symm.trans old)
  · exact fits (y:=i-1) (by omega) (v.inbound.symm.trans src)
  rw [←made]
  exact ⟨le_self_add,le_self_add⟩



end

section
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} 
   {lo hi w u t : Time} 
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
variable (path : Route a j r f lo hi) (on : r.inside j.s i)
  (low : lo ≤ u) (high : t ≤ hi) (d : PhysicalRead j.A (r.site i) u t)
include path on low high d

end

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
