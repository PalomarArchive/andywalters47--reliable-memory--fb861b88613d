module

public import Gacs.Paper.Frontier.ReceiptActual
public import Gacs.Paper.Frontier.ReceiptCoilShot
public import Gacs.Paper.Frontier.ReceiptPreserveToken

/-! §19.4 → commonLatch. A stable extended donor need not be
canonical when every active utility pitch receives the packet.
The alternative for at most two missing intervals requires a real
codeword at the sender. Tag validity is a separate 2-of-3 test. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

variable {hi cut : Time} {read : ℕ → Time} {src : ℤ} {c v : Time} {d : Bool}
local notation "a₀" => Ribbon.receiver305 g

def feed (read : ℕ → Time) (src : ℤ) (d : Bool) (i : ℕ) :=
  ∃ (r : Channel.Line) (h : ℤ) (sp : ℕ) (s₀ lo start : Time),
    (!r.k) = d ∧ r.touches = false ∧
    Coil.Supply a₀ j r src e.x h sp i i s₀ lo start (read i) ∧
    EarlyStrip.margin j (seedAt j.s e.u) ≤ start ∧
    ∀ m ∈ Set.Icc start (read i),
      Ballot.bit j (point j src i) m = false ∧ heightAt j src i m < j.s.compute

def heard (read : ℕ → Time) (src : ℤ) (d : Bool) (i : ℕ) :=
  0 < read i ∧ feed g j e read src d i

structure PacketBand (read : ℕ → Time) (src : ℤ) (c : Time) (d : Bool) : Prop where
  body : ∃ l u k, Stretch j src l u k ∧ c ∈ Set.Icc l u ∧
    ∀ i, Preserve.watched j i → heard g j e read src d i →
      Set.Icc (EarlyStrip.margin j (seedAt j.s e.u)) (read i) ⊆ Set.Icc l u
  channel : (∀ i b, Post.uses j.s i b → heard g j e read src d i) ∨
    (Post.native a₀ j src c ∧ ∃ base, ∀ i b, Post.uses j.s i b → Preserve.away base i →
      heard g j e read src d i)
  votes : ∃ f : Fin 3, ∀ k, k ≠ f → heard g j e read src d (controlPitch j k)

def ExtendedGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    {hi cut read src d c v q t},
    Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) → lateBlock g j e hi cut →
    (∀ i, Preserve.watched j i → (Post.memory j e.x i cut).latch.receiving = false) →
    crossings g j e hi cut read → PacketBand g j e read src c d →
    Ten.nearSide j.s.next.B e.x d src → src ≠ Ten.shift e.x d j.s.next.B →
    q ∈ Set.Ioo e.u e.v → Nineteen.last j.r j.h src v q →
    currentWord j.r j.h src c v → j.U.L.present (retained j.r j.h src v) →
    payAt g j e t ∈ Set.Icc c q →
    let p := terminal g j e cut
    backed g j e d (p.roll read d) (p.pin (Ribbon.receiver305 g) j read d) t
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
