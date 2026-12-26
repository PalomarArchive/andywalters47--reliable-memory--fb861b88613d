module

public import Gacs.Paper.Frontier.ReceiptCoilLight

/-! §18.4. The actual terminal stamp at the leading member never invokes the nonfinal reserve. Under acknowledgment and a vacant upstream slot it clears. -/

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
theorem releaseLamp (head : i+1=q) (own : p.home = r.L)
    (seen : x i = some p) (blank : x (i-1)=none) (ack : x (i+1)=some p)
    (rear : Joint r.L q (i-1) x) (fore : Joint r.L q i x) :
    (Live.sent s .guarded c k l f).map (r.read s) = none := by
  have arm := firstHalf r s (show i<q by omega)
  have now : c.center.mail k false f = some (markAt p) := by
    have here := v.center
    rw [arm,seen] at here
    exact here
  have nonfinal : ((markAt p).target:ℤ)=Live.endAddr s (!k) := by
    rw [truth v.toRange seen]
    exact (Mail.trailing _ _ _).mpr (by omega)
  have rest : Live.reserveHead s .guarded c k f (markAt p) = false := by
    simp [Live.reserveHead,nonfinal]
  have ready : Drain.ready q i x := by
    intro b h;rw [blank] at h;contradiction
  have mv := carryingRead v rear fore
  rw [arm,coast,seen] at mv
  dsimp only at mv
  rw [ite_eq_left (And.intro ready (Or.inl ack)),blank] at mv
  rw [arm]
  by_cases post : Live.post s .guarded c k f = none
  · simp only [Live.sent,Live.edit,Bool.not_false,↓reduceIte,post]
    exact mv
  have clear : Live.post s .guarded c k f = some .clear := by
    rw [Live.post,now] at post ⊢
    dsimp only at post ⊢
    rw [rest] at post ⊢
    split_ifs at * <;> first | contradiction | rfl
  simp only [Live.sent,Live.edit,Bool.not_false,↓reduceIte,clear]
  rfl


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
