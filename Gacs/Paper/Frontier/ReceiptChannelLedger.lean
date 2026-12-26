module

public import Gacs.Paper.Frontier.ReceiptChannelRule

/-! §18.1. Decode precisely a raw rack at each active index without assuming
the carrier is a member. Blank indices before the first sender stay blank. -/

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
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.parcel j.s (turn i)

theorem off (h : ¬sites i) : L t i = none := by
  unfold row ClearLine.lane tap
  rw [ite_eq_right h]

theorem onSite (h : sites i) : L t i =
    (box a j (j.h (cells i) t) k (turn i) f).map (r.read j.s) := by
  unfold row ClearLine.lane tap
  rw [ite_eq_left h]; rfl

namespace Valid
variable (ok : Valid a j r f t)
include ok

theorem info (hit : L t i = some p) :
    sites i ∧ Scope q i p ∧ (r.L:ℤ) ≤ p.home ∧
      box a j (j.h (cells i) t) k (turn i) f = some (codeAt p) := by
  by_cases use : sites i
  · rw [onSite use] at hit
    obtain ⟨z,seen,d⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨m,low,bound,old⟩ := ok i use z seen
    rw [←old,readInk (shifted low bound.stop)] at d
    exact ⟨use,d ▸ bound,d ▸ low,by rw [←d,old,seen]⟩
  rw [off use] at hit
  contradiction

theorem range : Range r j.s (L t) :=
  ⟨fun _ _ h => (ok.info h).2.1,fun _ _ h => (ok.info h).2.2.1⟩

theorem atBank (on : sites i) : box a j (j.h (cells i) t) k (turn i) f =
    write r j.s (turn i) (L t i) := by
  rw [onSite on]
  cases h : box a j (j.h (cells i) t) k (turn i) f with
  | none => rfl
  | some z =>
    obtain ⟨m,low,bound,old⟩ := ok i on z h
    rw [Option.map_some,←old,readInk (shifted low bound.stop)];rfl

theorem size (i : ℤ) : (Store.header j.s).optional.ok (write r j.s (turn i) (L t i)) := by
  by_cases on : sites i
  · rw [←ok.atBank on]
    exact storedAll a.frame j.n (j.h _ t) _ _ _
  rw [off on]; intro _ eq; contradiction

theorem key (i : ℤ) : keyed j.s (write r j.s (turn i) (L t i)) := by
  intro z seen
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact markKey (ok.range.home h) _ _ _
end Valid

/-- For the purely temporal projection, replace a live kind by the
occupied label used by MemberRun. Neither history, transition, switch,
nor observed port is altered. The actual membership tests in the post
rule use the old unmodified actor throughout. -/
def busy {s : Level} {S D : Type} (A : Scene s S D) : Scene s S D :=
  { A with F := fun z => { A.F z with kind := if (A.F z).kind.live then .member else .vac } }

theorem occupied (route : Survey a j r f lo hi) (first : lo ≤ hi) (on : sites i) :
    MemberRun (busy j.A) (cells i) lo hi := by
  refine ⟨⟨j.ground.regular,j.ground.tests,j.ground.fitting,?_⟩,first,?_,route.tests _ on⟩
  · intro z up
    apply j.ground.letters
    change Kind.live (if (j.A.F z).kind.live then .member else .vac) at up
    split at up
    · assumption
    exact False.elim (up.1 rfl)
  · intro t now
    have yes : (j.A.F (j.h (cells i) t)).kind.live := route.live _ on _ now
    exact ite_eq_left yes

theorem physical {x : ℤ} (d : PhysicalRead (busy j.A) x u t) :
    PhysicalRead j.A x u t := ⟨d.before,d.short,d.called,d.held,d.stable⟩

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
