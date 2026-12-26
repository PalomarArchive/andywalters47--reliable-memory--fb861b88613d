module

public import Ports.Groups

/-! CLAUDE_1, 24 December 2026. §18. **What the installed mail does for one sample at one cell**, in the words of the task. The two facts of `Single` are
theorems on the installed mail (`Sample23`, `Bridge23`, `Hush23`). They speak of one cell, its own calls, and one standing line of cells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option exponentiation.threshold 6000
variable {g : Goal}

/-- Place `i` on the line that leaves the colony at `o` in direction `k`, passes `c` cells and lands after a rest of `gap`. The rest lies before the
`c` cells if they belong to the landing colony (`mine`), else behind them. -/
def lineAt (s : Level) (k mine : Bool) (o : ℤ) (c gap i : ℕ) : ℤ :=
  (if k then o else o+((s.Q:ℤ)-1)*(s.B:ℤ)) + (if k then 1 else -1) *
    ((i:ℤ)*(s.B:ℤ) + (if i < (if mine then s.Q else s.Q+c) then 0 else (gap:ℤ)))

/-- Where the line lands. -/
def landAt (s : Level) (k : Bool) (o : ℤ) (c gap : ℕ) : ℤ := o + (if k then 1 else -1) * (((s.Q:ℤ)+c)*(s.B:ℤ)+gap)

/-- **One arm fills the gap** throughout, in the color of its own colony. -/
structure OneArm (j : Stage (Assembly.receiver.design g) g.val) (k mine : Bool) (o : ℤ) (c gap : ℕ) (L H : Time) : Prop where
  live : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, (j.A.F (j.h (lineAt j.s k mine o c gap i) t)).kind.live
  young : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, Ballot.ageAt j (lineAt j.s k mine o c gap i) t < j.s.process
  address : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H,
    ((j.cell (j.h (lineAt j.s k mine o c gap i) t)).2.core.val.addr.val:ℤ) = Live.Mail.place j.s k (if mine then (i:ℤ)-(j.s.Q+c) else i)
  other : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, (j.cell (j.h (lineAt j.s k mine o c gap i) t)).2.kind ≠ .member
  ink : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H,
    (j.A.F (j.h (lineAt j.s k mine o c gap i) t)).color = rowHue j (if mine then landAt j.s k o c gap else o) t

/-- The dates of one slot at one open cell. `n` is the age of the slot. -/
structure OneCell (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ) (n : ℕ) (L H : Time) (call : Time → Time → Prop) : Prop where
  slot : ∃ q, 0 < q ∧ q ≤ 512 ∧ n = q*FiveEcho.spacing j.s
  room : 4096*j.s.Q < FiveEcho.spacing j.s
  young : n+FiveEcho.spacing j.s ≤ j.s.compute
  order : L ≤ H
  first : Ballot.ageAt j x L ≤ n
  last : n+4096*j.s.Q ≤ Ballot.ageAt j x H ∧ Ballot.ageAt j x H < n+FiveEcho.spacing j.s
  strand : Verdict.Strand (Set.Icc L H) (Ballot.ageAt j x) (fun t => Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x t)) call
  phys : ∀ u v, call u v → PhysicalRead j.A x u v
  role : ∀ t ∈ Set.Icc L H, (j.cell (j.h x t)).2.kind = .member
  listens : ∀ t ∈ Set.Icc L H, n < Ballot.ageAt j x t → (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x t)).latch.receiving = true

/-- **The mail for one sample at one cell.** -/
structure Single (j : Stage (Assembly.receiver.design g) g.val) : Prop where
  word : ∀ {k mine : Bool} {o y : ℤ} {c gap m n : ℕ} {L H l : Time} {call : Time → Time → Prop},
    y = landAt j.s k o c gap → OneArm j k mine o c gap L H → gap < j.s.B → c < j.s.Q →
    (∀ t ∈ Set.Icc L H, Thrust.Ready j o t) → (∀ t ∈ Set.Icc L H, members j.r j.h y t) →
    (∀ i < 2*j.s.Q+c, ∀ t ∈ Set.Icc L H, guard j.M j.h (lineAt j.s k mine o c gap i) t true) →
    (∀ i < j.s.Q, ∀ t ∈ Set.Icc L H, heightAt j y i t < j.s.process) → m < j.s.Q → OneCell j (point j y m) n L H call →
    l ∈ Set.Icc L H → n < heightAt j y m l → L+((3*j.s.Q : ℕ):Time)*(2*j.s.high) ≤ l →
    (∀ t ∈ Set.Icc L H, n+4096*j.s.Q ≤ heightAt j y m t → l+((200*j.s.Q : ℕ):Time)*j.s.high ≤ t) →
    ∀ {b : Bool}, (∀ t ∈ Set.Icc L H, b = decide ((c = 0 ∧ gap = 0) ∧ rowHue j o t = rowHue j y t)) →
    ((Post.memory j y m H).latch.port (!k)).adj = b ∧ ∃ s ∈ Set.Icc L H, ∀ lane,
      Post.digit j y m H (!k) lane = Serving.plane j o s m (Slot.box Slot.util lane)
  silent : ∀ {e : j.Task} {i n : ℕ} {L H : Time} {call : Time → Time → Prop}, OneCell j (point j e.x i) n L H call → i < j.s.Q → ∀ d : Bool,
    (∀ t ∈ Set.Icc L H, members j.r j.h e.x t) →
    (∀ x, e.x-2*(j.s.next.B:ℤ) ≤ x → x < e.x+3*(j.s.next.B:ℤ) → ∀ t ∈ Set.Icc L H, guard j.M j.h x t true) →
    (∀ u ∈ Set.Icc L H, heightAt j e.x i u+1 = n+4096*j.s.Q → L+((7*j.s.Q : ℕ):Time)*j.s.high < u) →
    (∀ t ∈ Set.Icc L H, ∀ o, Ten.nearSide j.s.next.B e.x d o → ¬Thrust.Speaks j o t) →
    (∀ lane, Post.digit j e.x i H d lane = false) ∧ ((Post.memory j e.x i H).latch.port d).adj = false

/-- **The gaps are filled**: up to four samples excepted, whenever a ready colony stands off the task and the strike is away, the cells between
the two colonies are one arm throughout the sample. -/
def Filled (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : Prop :=
  ∀ (e : j.Task) (init : j.startBirth), Twenty.guarded j.r j.h e.x e.a true → Gated.Near e →
    (∃ t, smudge j.s j.L j.h e.x e.a t) → ∀ P T L H, Plan e (itinerary e GTargets.relight_bound init) P T L H →
      ∃ lost : Finset (ℕ × ℕ), lost.card ≤ 4 ∧ ∀ b < 32, ∀ m < 16, (b,m) ∉ lost → Deposit.Quiet e (L b) (H b) m →
        ¬risk (completed e).window (L b m-3000*j.s.high) (H b m) → ∀ k o, Ten.nearSide j.s.next.B e.x k o →
        (∀ t ∈ Set.Icc (L b m) (H b m), Thrust.Ready j o t) → ∀ c gap, 0 < c → c < j.s.Q → gap < j.s.B →
          e.x = landAt j.s (!k) o c gap → ∃ mine, OneArm j (!k) mine o c gap (L b m) (H b m)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
