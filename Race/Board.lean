module

public import Race.Works
public import Race.Dates
public import Race.Demand

/-! §21.11. The plan of one block. First homes with few digits are tried, scale after scale; `stopped` tells that a home with
almost all digits has been seen. All the time the calls of the homes with almost all digits are wanted to be 0, except
those of the chosen ones in the finish. All is decided from the past. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
open Race.Dates (many spent)
variable {g : Goal}

namespace Spot
variable (p : Spot g)

/-- The largest number of digits, that at which the finish begins, and the last one of the paid climb. -/
def top : ℕ := sizeRank (5*((installed g).lev p.n).Q)
def low : ℕ := p.top-24
def quick (J : ℕ) : ℕ := p.top-J

/-- The dates of a block which begins at x. -/
def lagU : ℝ := 1600*4^p.top
def t₁ (x : ℝ) : ℝ := x + 90*p.lagU
def tJ (x : ℝ) : ℝ := p.t₁ x + 68010*4^p.low
def mile (x : ℝ) (κ : ℕ) : ℝ := x + (100+10*((κ:ℝ)-p.low))*p.lagU
def ending (x : ℝ) : ℝ := x + 351*p.lagU

/-- How far from the first home, in bodies. -/
def Rad : ℕ := 100000000000*4^p.low
/-- The distance with which the finish begins, in bodies. -/
def wide : ℕ := 500000000000*4^p.low

/-- The date of the round a of the scale ρ. -/
def when (J C : ℕ) (x : ℝ) (ρ a : ℕ) : ℝ := Race.Dates.date (p.quick J) C (p.t₁ x) (2*ρ) a

/-- The round a of the scale ρ. -/
def job (J C : ℕ) (x : ℝ) (ρ a : ℕ) : Job :=
  ⟨ρ,p.when J C x ρ a,384128*((p.when J C x ρ a-p.t₁ x)+2^(2*ρ))+96032*2^(2*ρ)⟩

/-- The attempt with which the finish begins. -/
def bridge (x : ℝ) : Job := ⟨p.low,p.tJ x,2*p.Rad⟩

/-- The middle of the clean side, a little toward the target. -/
def post (w : Sample (installed g).base) : ℤ :=
  if station (installed g) p.n p.x w ≤ p.x then station (installed g) p.n p.x w+5*big (installed g).plan p.n
  else station (installed g) p.n p.x w-5*big (installed g).plan p.n

/-- A home with almost all digits, seen not long before the first date. -/
def giant (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (c : ℤ) : Prop :=
  (∃ (s κ : ℕ), p.low ≤ κ ∧ p.sees w hw c (rank κ) s ∧ (s:Time) ≤ p.clk (p.t₁ x) ∧ p.clk (p.t₁ x-6001*4^κ) ≤ s) ∧
    |c-p.post w| ≤ 7*big (installed g).plan p.n

def small (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (c : ℤ) : Prop :=
  p.sees w hw c (fun _ _ => True) (p.clk (p.t₁ x)) ∧ |c-p.post w| ≤ 7*big (installed g).plan p.n

/-- The home with which the block begins. -/
def base (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) : ℤ :=
  pickOr (p.giant x w hw) (pickOr (p.small x w hw) (p.post w))

/-- A home with almost all digits has been seen near by. -/
def stopped (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (l : ℕ) : Prop :=
  ∃ s : ℕ, p.clk (p.t₁ x) ≤ s ∧ s+9010*p.hi ≤ l ∧ ∃ (c : ℤ) (κ : ℕ), p.low ≤ κ ∧ p.sees w hw c (rank κ) s ∧
    |c-p.base x w hw| ≤ (p.Rad:ℤ)*p.body'

/-- The home which is to win at the size κ in the finish. -/
def champ (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) : ℤ :=
  pickOr (fun c => p.sees w hw c (rank κ) (p.clk (p.mile x κ)) ∧ |c-p.base x w hw| ≤ (farOf (p.round w hw) p.wide κ:ℤ)*p.body') (p.base x w hw)

/-- The large calls which ought to be 1. -/
def cheer (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) (y : ℤ) (l : ℕ) : Prop :=
  κ = p.low ∧ p.loud w hw (p.base x w hw) (p.bridge x) κ y l ∧ ((l+5*p.hi:ℕ):Time) ≤ p.clk (p.tJ x+13602*4^p.low) ∨
    p.low < κ ∧ p.clk (p.mile x κ+p.lagU/2) ≤ l ∧ (l:Time) ≤ p.clk (p.mile x κ+8*p.lagU) ∧ y = p.champ x w hw κ

/-- A round of the climb. -/
def climbs (J C : ℕ) (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (ρ a : ℕ) (b : Bool) (κ : ℕ) (y : ℤ) (l : ℕ) : Prop :=
  p.toll w hw (p.base x w hw) (p.job J C x ρ a) κ y l ∧ ¬p.stopped x w hw l ∧ b = !decide (p.loud w hw (p.base x w hw) (p.job J C x ρ a) κ y l)

/-- The large calls. -/
structure large (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) (y : ℤ) (l : ℕ) : Prop where
  call : p.call w hw κ y l
  size : p.low ≤ κ
  lo : p.clk x ≤ l
  hi : ((l+5*p.hi:ℕ):Time) ≤ p.clk (p.ending x)
  close : |y-p.post w| ≤ 30*big (installed g).plan p.n

/-- The finish. -/
inductive ends (J C : ℕ) (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) (y : ℤ) (l : ℕ) : Bool → Prop
  | middle (ρ : ℕ) : p.quick J < ρ → ρ < p.low → p.toll w hw (p.base x w hw) (p.job J C x ρ 0) κ y l →
      ends J C x w hw κ y l (!decide (p.loud w hw (p.base x w hw) (p.job J C x ρ 0) κ y l))
  | bridge : κ+1 = p.low → p.toll w hw (p.base x w hw) (p.bridge x) κ y l → ends J C x w hw κ y l true
  | large : p.large x w hw κ y l → ends J C x w hw κ y l (!decide (p.cheer x w hw κ y l))

/-- What a round wants: one of the climb, or the finish. -/
def plan (J C : ℕ) (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) : Option (ℕ × ℕ) → Lift21.Request → Prop
  | some (ρ,a), (b,y,t) => ∃ κ l : ℕ, t = l ∧ ρ ≤ p.quick J ∧ a < many (p.quick J) C (2*ρ) ∧ p.climbs J C x w hw ρ a b κ y l
  | none, (b,y,t) => ∃ κ l : ℕ, t = l ∧ p.ends J C x w hw κ y l b

/-- What the plan needs of the numbers. -/
structure Fits (J C : ℕ) (x : ℝ) : Prop where
  deep : J ≤ p.top
  steep : 25 ≤ J
  many' : 0 < C
  few : C ≤ 4^(J-24)
  x0 : 0 ≤ x
  start : SelfOrg.start (installed g).plan p.n + 9100*p.hi ≤ p.clk x
  stop : p.ending x*p.beat + 12288*(((installed g).lev p.n).Q:ℝ)*(p.hi:ℝ) ≤ (p.stop:ℝ)

variable {p} {J C : ℕ} {x : ℝ} {w v : Sample (installed g).base} {hw : w ∈ p.waits} {hv : v ∈ p.waits}

namespace Fits
variable (F : p.Fits J C x)
include F

theorem lowEq : p.top = p.low+24 := by have := F.deep; have := F.steep; unfold low; omega
theorem quickLow : p.quick J < p.low := by have := F.deep; have := F.steep; unfold low quick; omega

theorem top4 : (4:ℝ)^p.top = 281474976710656*4^p.low := by rw [F.lowEq,pow_add]; norm_num; ring

theorem lagEq : p.lagU = 450359962737049600*4^p.low := by unfold lagU; rw [F.top4]; ring

theorem small' : C*4^p.quick J ≤ 4^p.low := by
  have := F.deep; have := F.steep
  calc C*4^p.quick J ≤ 4^(J-24)*4^p.quick J := Nat.mul_le_mul_right _ F.few
    _ = 4^p.low := by rw [←pow_add]; congr 1; unfold low quick; omega

theorem t₁0 : 0 ≤ p.t₁ x := by have := F.x0; unfold t₁ lagU; positivity

omit F in
theorem from₁ (_F : p.Fits J C x) (ρ a : ℕ) : p.t₁ x ≤ p.when J C x ρ a := Race.Dates.date_from _ _ _

/-- The rounds of the scales below the finish are before the bridge. -/
theorem till {ρ a : ℕ} (h : ρ < p.low) (ha : a ≤ many (p.quick J) C (2*ρ)) : p.when J C x ρ a ≤ p.tJ x :=
  Race.Dates.date_le (by omega) ha F.small'

omit F in
theorem next (_F : p.Fits J C x) (ρ a : ℕ) : p.when J C x ρ (a+1) = p.when J C x ρ a + 13602*4^ρ := by
  unfold when; rw [Race.Dates.date_succ,pow_mul]; norm_num

theorem β0 (ρ a : ℕ) : 0 ≤ (p.job J C x ρ a).β := by
  have := F.from₁ ρ a
  unfold job
  have : 0 ≤ p.when J C x ρ a-p.t₁ x := by linarith
  positivity

theorem βle {ρ a : ℕ} (h : ρ < p.low) (ha : a ≤ many (p.quick J) C (2*ρ)) : (p.job J C x ρ a).β + 24100*4^ρ ≤ 27000000000*4^p.low := by
  have h1 := F.till h ha
  have h2 : (4:ℝ)^ρ ≤ 4^p.low := pow_le_pow_right₀ (by norm_num) h.le
  unfold tJ at h1
  change 384128*((p.when J C x ρ a-p.t₁ x)+2^(2*ρ))+96032*2^(2*ρ)+_ ≤ _
  have h3 : (0:ℝ) < 4^p.low := by positivity
  rw [pow_mul]
  norm_num
  linarith

theorem capEnd : p.clk (p.ending x) + 12288*(((installed g).lev p.n).Q:Time)*((installed g).lev p.n).high ≤ p.stop := by
  rw [←NNReal.coe_le_coe]
  push_cast
  rw [clk_coe (by have := F.x0; unfold ending lagU; positivity)]
  exact F.stop

theorem endStop : p.clk (p.ending x) ≤ p.stop := le_self_add.trans F.capEnd

theorem tJEnd : p.tJ x + 13602*4^p.low + p.lagU ≤ p.mile x (p.low+1) := by
  unfold tJ t₁ mile
  rw [F.lagEq]
  have : (0:ℝ) < 4^p.low := by positivity
  push_cast
  linarith

theorem mileEnd {κ : ℕ} (h : κ ≤ p.top+1) : p.mile x κ + p.lagU ≤ p.ending x := by
  unfold mile ending
  have h1 : (κ:ℝ) ≤ p.low+25 := by have := F.lowEq; exact_mod_cast (by omega : κ ≤ p.low+25)
  have : 0 < p.lagU := by unfold lagU; positivity
  have := mul_le_mul_of_nonneg_right (by linarith : 100+10*((κ:ℝ)-p.low) ≤ 350) this.le
  linarith

theorem jump : p.tJ x + 13602*4^p.low ≤ p.ending x := by
  have := F.tJEnd
  have := F.mileEnd (κ:=p.low+1) (by have := F.lowEq; omega)
  have : 0 < p.lagU := by unfold lagU; positivity
  linarith
end Fits
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
