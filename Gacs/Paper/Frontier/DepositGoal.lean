module

public import Gacs.Paper.Frontier.DepositDatum
public import Gacs.Paper.Frontier.WorkBandTally
public import Gacs.Paper.Frontier.ShelterSlice

/-! §§19.7, 19.11–12 and 20.2. Positive pin for a continuing output.
The deterministic and random contributions are sampled on the lower strip
before the pointwise installation. The past damage set and the two
exceptional pairs are the ones used by Installed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)

set_option maxRecDepth 4200
/-- A launch certificate concerns the three separate output banks,
never a trusted final majority or an assumed decoded output. -/
def GoalAt : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (o : ℤ) (query v date snap : Time) (z : j.U.S)
    (rounds : Fin 3 → Set Time) (scar : Fin 2 → ℕ),
    z ∉ j.U.L.bad → Nineteen.last j.r j.h o date v →
    Twenty.separated j.s rounds →
    (∀ i, Twenty.outside scar i.val →
      rail a j o snap markedSlot i = (packet a j).code.encode (body a j z) i) →
    (∀ k, Disjoint (rounds k) {t | Twenty.smudge j.s j.L j.h o query t} →
      ∀ i, Twenty.outside scar i.val →
        rail a j o snap (Slot.vote k.val) i = (packet a j).code.encode (pulse a j z) i) →
    (∀ i, Twenty.outside scar i.val → ∀ b,
      rail a j o date Slot.util i b =
        (rail a j o snap markedSlot i b ^^
          majority (fun k : Fin 3 => rail a j o snap (Slot.vote k.val) i b))) →
    Twenty.finish j.r j.h o query v z

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
