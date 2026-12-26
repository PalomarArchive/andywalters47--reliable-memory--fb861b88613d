module

public import Gacs.Paper.Frontier.ReceiptCoilAny

/-! §18.4. An actual leading vacancy or the next pitch's own stamp fires the guarded post with the observed age and datum. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {s : Level} {r : Line} {f : Live.Field} {i h y : ℤ} {c : Ten.Input Card}
  {p b : Token} {x : Lane}
local notation "l" => r.land s i
local notation "q" => r.q s
local notation "k" => r.k
local notation "markAt" => r.parcel s false
variable (v : Channel.Window r s x i c f)
include v

theorem pushLamp (short : i<q) (before : c.center.here.age < s.growing)
    (blank : x i = none) (lit : lamp q i x) :
    Live.post s .guarded c k f = some (.post (Live.issued c.center.here f)) := by
  have active := v.body.mpr (.inl short)
  have arm := firstHalf r s short
  have current := v.center.trans (show write r s l (x i) = none by rw [blank];rfl)
  have behind := v.inbound
  have beyond := v.ahead
  have place : c.center.here.addr = Mail.place s k (i-r.L) := by
    rw [v.pos,spot,arm];rfl
  rw [arm] at current behind beyond
  rw [Live.post,current]
  simp only [active,Bool.not_true,decide_eq_false (not_le.mpr before),
    show (Reading.guarded == Reading.literal) = false by rfl,Bool.false_and,Bool.false_or,
    Bool.false_eq_true,↓reduceIte]
  apply ite_eq_left
  rw [Bool.or_eq_true]
  rcases lit with ⟨endAt,clear,free⟩|⟨b,present,home⟩
  · left
    rw [Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr (place.trans ((Mail.leading s k _).mpr ?_)),?_⟩
    · unfold Line.q at endAt;omega
    simp only [Live.turnFree,show (Reading.guarded == Reading.literal) = false by rfl,
      Bool.false_or,behind,clear,Bool.and_eq_true]
    refine ⟨rfl,?_⟩
    rw [Bool.or_eq_true]
    rcases free with empty|⟨p,tag,home⟩
    · left;rw [beyond,empty];rfl
    right
    have finished := v.completed tag (by omega)
    rwa [arm] at finished
  right
  rw [beyond,present]
  change ((((markAt b).target:ℤ) == c.center.here.addr+dir k) = true)
  rw [beq_iff_eq,truth v.toRange present,place,←Mail.sweep,Mail.unique]
  omega

def emission (i : ℤ) (c : Ten.Input Card) (f : Live.Field) : Token :=
  ⟨i,c.center.here.age,(Live.issued c.center.here f).flag⟩

theorem pushInk (short : i<q) :
    markAt (emission i c f) = Live.issued c.center.here f := by
  have place : c.center.here.addr = Mail.place s k (i-r.L) := by
    rw [v.pos,spot,firstHalf r s short];rfl
  unfold Line.parcel Line.raw Drain.packet Mail.mark Live.issued
  dsimp only [emission]
  rw [place]
  rfl

theorem pushOne (short : i<q) (before : c.center.here.age < s.growing)
    (blank : x i = none) (lit : lamp q i x) :
    (Live.sent s .guarded c k l f).map (r.read s) = some (emission i c f) := by
  have arm := firstHalf r s short
  obtain ⟨slot,_⟩ := rearPlace v.inside (.inl short) arm
  rw [spot,arm] at slot
  simp only [arm,Live.sent,Live.edit,Bool.not_false,↓reduceIte,pushLamp v short before blank lit,
    ←pushInk v short]
  exact congrArg some (readInk (p:=emission i c f) (r:=r) slot)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
