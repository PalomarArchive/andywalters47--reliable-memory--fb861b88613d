module

public import Vote.Intervals
public import Gacs.Paper.Frontier.ChargeUpdate

/-! CLAUDE_1, 22 December 2026. The lab's ChargePath for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


variable {h : Plan e} {i : ℕ} {u v t : Time}
open Banks.Patch

/-- A retained position is paid for by one masked trajectory, for
all six passes and through the actual pre-terminal reading. -/
def Holds (h : Plan e) (i : ℕ) :=
  ∀ a b, e.u ≤ a → a + 2*j.s.high ≤ b → b < h.summit →
    ¬risk e a b →
    Curtain.carries e i a h.summit

abbrev mem (e : j.RecoveryWindow) (i : ℕ) (u : Time) :=
  Crossing.memory (picked g) j e.y i u
abbrev age (e : j.RecoveryWindow) (i : ℕ) (u : Time) := heightAt j e.y i u

structure Path (h : Plan e) (i : ℕ) (u : Time) : Prop where
  before : u < h.summit
  life : MemberRun j.A (point j e.y i) u h.summit
  on : i < j.s.Q
  addr : ∀ t ∈ Set.Ico u h.summit, (j.cell (j.h (point j e.y i) t)).2.core.val.addr.val = i
  low : ∀ t ∈ Set.Ico u h.summit, age e i t < j.s.U-1
  mono : ∀ s t : Time, u ≤ s → s ≤ t → t ≤ h.summit → age e i s ≤ age e i t

theorem Path.later (p : Path h i u) (le : u ≤ v) (lt : v < h.summit) :
    Path h i v :=
  ⟨lt,p.life.during le lt.le le_rfl,p.on,
    fun _ d => p.addr _ ⟨le.trans d.1,d.2⟩,fun _ d => p.low _ ⟨le.trans d.1,d.2⟩,
    fun _ _ l => p.mono _ _ (le.trans l)⟩

theorem Path.advance (p : Path h i u) (le : u ≤ t) (lt : t < h.summit)
    (P : ℕ → Memory → Prop) (seed : P (age e i u) (mem e i u))
    (step : ∀ v ∈ Set.Ico u t, ∀ d y, age e i v ≤ d → d ≤ age e i v+1 →
      Update j.s i (age e i v) (mem e i v) y →
      P (age e i v) (mem e i v) → P d y) :
    P (age e i t) (mem e i t) := by
  refine Crossing.localTrace (a:=picked g) (j:=j) (o:=e.y) (i:=i) P
    (p.life.during le_rfl le lt.le) (fun _ d => p.low _ ⟨d.1,d.2.trans_lt lt⟩) seed ?_
  intro v w before after order paid inc
  have d := before.2.trans lt
  exact step v before _ _ (p.mono v w before.1 order.le (after.2.trans lt.le)) inc
    (Banks.Patch.update (picked g) j paid (p.life.live v ⟨before.1,d.le⟩)
      (p.life.live w ⟨after.1,after.2.trans lt.le⟩) (p.low v ⟨before.1,d⟩)
      (p.addr v ⟨before.1,d⟩) p.on (funded j))

theorem begins (r : Fin 3) (on : i < j.s.Q) (paid : Holds h i)
    (dry : ¬risk e (h.ca r) (h.cb r))
    (date : u ∈ Set.Icc (h.ca r) (h.cb r)) (start : Banks.openAt j.s r ≤ age e i u) :
    Path h i u := by
  have cut := h.compute r
  have bound := date.2.trans_lt cut.right.hi
  have z := roundZone h dry
  have a := paid _ _ cut.left.lo.le (length h r) cut.right.hi dry
  have warm : j.pinTime (h.ca r) Twelve.reach ≤ u := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2814:Time) ≤ 2820) zero_le) _).trans (z.heated on date.1 date.2 start).le
  refine ⟨bound,a.1.during date.1 bound.le le_rfl,on,?_,?_,?_⟩
  · exact fun _ d => Curtain.atPitch (Gap15.affordable (funded j)) a
      (z.strip.rows _ ⟨le_rfl,cut.order.le⟩) on ⟨date.1.trans d.1,d.2.le⟩
  · exact fun _ d => a.2.1 _ ⟨date.1.trans d.1,d.2⟩
  · exact fun _ _ l => Curtain.clock a (warm.trans l)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
