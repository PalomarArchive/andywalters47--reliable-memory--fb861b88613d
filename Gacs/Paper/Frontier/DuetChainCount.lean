module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainBook

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

/-- The clock grid is common even for asynchronous layers. Clip the
first and last grid intervals rather than assuming an aligned start. -/
theorem ledger (P : Panel (g:=g) j o a b) (start : a+6600000000*j.s.high ≤ u)
    (uv : u ≤ v) (vb : v ≤ b) : Log (g:=g) j o a u v := by
  have bit {z w : Time} (uz : u ≤ z) (zw : z ≤ w) (wb : w ≤ b)
      (h : ∀ t, z ≤ t → t < w → ⌊t⌋₊ = ⌊z⌋₊) : Log (g:=g) j o a z w := by
    rcases zw.eq_or_lt with e|e
    · subst w;exact stayLog _ _ _ _
    refine Change.log ⟨P,start.trans uz,e,wb,?_⟩
    intro x t zt tw
    exact (j.gridline x t).trans ((congrArg (fun k : ℕ => j.h x (k:Time)) (h t zt tw)).trans
      (j.gridline x z).symm)
  have cap : ∃ n : ℕ, ⌊v⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,h⟩ := cap
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases eq : ⌊v⌋₊ = ⌊u⌋₊
    · exact bit le_rfl uv vb (fun t l r =>
        le_antisymm ((Nat.floor_mono r.le).trans eq.le) (Nat.floor_mono l))
    have more : ⌊u⌋₊ < ⌊v⌋₊ := lt_of_le_of_ne (Nat.floor_mono uv) (Ne.symm eq)
    let k := ⌊v⌋₊-1
    have num : k+1 = ⌊v⌋₊ := by unfold k;omega
    let t : Time := (⌊v⌋₊:Time)
    let w : Time := max u (k:Time)
    have wt : w < t := max_lt ((Nat.floor_lt zero_le).mp more) (by unfold t;exact_mod_cast
      (by omega : k < ⌊v⌋₊))
    have tv : t ≤ v := Nat.floor_le zero_le
    have uw : u ≤ w := le_max_left _ _
    have wk : ⌊w⌋₊ = k := by
      have low : k ≤ ⌊w⌋₊ := (Nat.le_floor_iff zero_le).mpr (le_max_right _ _)
      have hi : ⌊w⌋₊ < ⌊v⌋₊ := (Nat.floor_lt zero_le).mpr wt
      omega
    have before := ih k (by omega) uw ((wt.le.trans tv).trans vb) wk.le
    have step := bit uw wt.le (tv.trans vb) (by
      intro z wz zt
      have first := Nat.floor_mono wz
      have last : ⌊z⌋₊ < ⌊v⌋₊ := (Nat.floor_lt zero_le).mpr zt
      omega)
    have tail := bit (uw.trans wt.le) tv vb (by
      intro z tz zv
      apply le_antisymm _ (Nat.floor_mono tz)
      simpa only [t,Nat.floor_natCast] using Nat.floor_mono zv.le)
    exact (before.paste step uw wt.le).paste tail (uw.trans wt.le) tv

theorem count : Count := by
  intro g j o a b u v P start uv vb
  exact (ledger P start uv vb).earned

theorem noMerge : NoMerge := by
  intro g j o a b u v m P start uv vb eq ok left right edge
  rcases (ledger P start uv vb).same eq m ok edge with old|l|r
  · exact old.1
  · exact (l.absence left).elim
  exact (r.absence right).elim

theorem onlyGifts : OnlyGifts := by
  intro g j o a b u v m D P start uv vb eq cap ok x stay before after
  have entry := (ledger P start uv vb).same eq
  dsimp only [x] at *
  cases D
  · change 0 < m at ok
    cases m with
    | zero => omega
    | succ i =>
      rw [west]
      rcases entry _ cap (reverse.mp after) with old|l|r
      · exact (before (reverse.mpr old.1)).elim
      · exact l
      exact (r.absence stay).elim
  change m < 128 at ok
  rw [east]
  rcases entry m ok after with old|l|r
  · exact (before old.1).elim
  · exact (l.absence stay).elim
  exact r

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

