module

public import Gacs.Paper.Frontier.ReceiptCoilAcrossSlot

/-! §18.4. Terminal active strip derived from the selected pitch's ordinary age and the true interior lag. The floor supplies its own quick calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {start z m v d₀ d₁ s₀ : Time} {h dst src : ℤ} {sn dn sp dp : ℕ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "due" => reportsBy j.s start
local notation "paidAt" => rolling j.s start
variable {endAt y₀ : Time} {α β : ℕ}
local notation "moment" => heightAt j dst dn
local notation "port" => Post.port j dst dn
local notation "mem" => Post.memory j dst dn
local notation "post" => Post.Read j dst d₀ d₁ dn
local notation "label" => ageAt j (cells h)
local notation "faceK" => (!r.k)
variable {high atCut : Time}
local notation "bound" => splitEnd j.s high
local notation "mother" => (Nineteen.place j.s src sn)

theorem earlierBody (body : j.BodyStrip src s₀ high sp) (top : hi ≤ high) :
    j.BodyStrip src s₀ hi sp :=
  ⟨body.fund,body.inside,
   fun z e t l d => body.dry z e t l (d.trans (add_le_add_left top _)),
   fun i on t d => body.safe i on t ⟨d.1,d.2.trans top⟩,
   fun t d _ => body.rows t ⟨d.1,d.2.trans top⟩,
   fun t d => body.low t ⟨d.1,d.2.trans_le top⟩⟩

theorem earlierPath (path : Channel.Route a j r f lo endAt) (last : hi ≤ endAt) :
    Channel.Route a j r f lo hi := by
  refine ⟨Channel.Survey.before a j r f path.toSurvey last,?_⟩
  intro e i low high u t left right call
  exact path.credit e i low high u t left (right.trans last) call

theorem oldOpen (body : j.BodyStrip src s₀ hi sp)
    (warm : EarlyStrip.margin j s₀ ≤ lo) (on : sn < j.s.Q) (loc : cells h = mother)
    (aligned : ∀ i, D ≤ i → i < q → ∃ m < j.s.Q, cells i = Nineteen.place j.s src m)
    (cut : label hi + j.s.Q = j.s.growing)
    (path : Channel.Route a j r .age lo endAt) (last : hi ≤ endAt)
    (entry : Entry a j r .age lo hi) (price : Price a j r .age lo hi)
    (quick : j.n = 0 ∨ ∀ i, D ≤ i → i < q → Quick j.A (cells i) lo hi)
    (deep : lo + 2*H ≤ z) (before : z ≤ start) (after : start ≤ hi)
    (blank : Channel.row a j r Live.Field.age z (q-1) = none) :
    RouteOpen a j r .age lo hi start := by
  have period := le_self_add.trans (deep.trans (before.trans after))
  have left := le_self_add.trans warm
  refine ⟨earlierPath path last,entry,price,by intro e;contradiction,?_,?_,
    ⟨z,deep,before,blank⟩⟩
  · intro i low top u date
    obtain ⟨m,good,place⟩ := aligned i low top
    rw [place]
    rw [loc] at cut
    have row := body.rows hi ⟨left.trans period,le_rfl⟩
    have old := body.monotone good (warm.trans date.1) date.2 le_rfl
    have pitch := pitch_distance (n:=j.s.Q-1) row.2.1 on m good (by omega) (by omega)
    change (stateRow j.r j.h src hi sn).age.val+j.s.Q = j.s.growing at cut
    change (stateRow j.r j.h src u m).age.val < _
    omega
  intro i low top
  rcases quick with floor|unseen
  · obtain ⟨m,good,place⟩ := aligned i low top
    rw [place]
    exact baseQuick a j (body.activeFor good left period le_rfl) floor
  exact unseen i low top


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
