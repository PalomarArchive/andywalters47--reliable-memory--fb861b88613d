module

public import Gacs.Paper.S17.StoppedLine

/-! 17.2 → Waiting.openSide. Discharge the exposure premise using the younger-site test at a work-period boundary. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

variable {pulse : S → Bool} {e : ℕ}

/-- A site strictly closer to the center than a genuine member
is also in the interior, even at odd colony widths. -/
theorem closer_inside {p q : Cell s} (interior : innerAddr s p.addr.val)
    (closer : Thirteen.ahead q p) : innerAddr s q.addr.val := by
  unfold Thirteen.ahead centerDist center at closer
  unfold innerAddr at interior ⊢
  have h : |p.addr.val-(s.Q:ℤ)/2| ≤ (s.Q:ℤ)/2 := abs_le.mpr ⟨by omega,by omega⟩
  have z := abs_lt.mp (closer.trans_le h)
  omega

/-- A missing young nonmember cannot supply an older member's
sibling comparison at an internal address. At a cut the younger
site would have to be a germ, which the real Finish never writes. -/
theorem missed {p q : Cell s} (lp : Twelve.legal p.toHead) (lq : Twelve.legal q.toHead)
    (active : p.kind = .member) (gap : q.kind ≠ .member)
    (fresh : q.age.val < s.U-1) (end₀ : ¬endCell j p.toHead)
    (k : siblings p q j) : False := by
  have ip := (inner_iff 0 _).mp ((placed 0 _ lp).1 active)
  rcases k.2.2.1 with common₀|split₀
  · exact gap (inside_peer lp lq active end₀ common₀ k.2.1)
  have good := split₀.second
  rcases split₀.crossing with ⟨_,_,old⟩|⟨close,young,last⟩
  · exact fresh.ne old
  have iq := closer_inside ip close
  have germ : q.kind = .germ := by
    by_contra notGerm
    rcases Gap15.cases_live k.2.1 notGerm with m|⟨r,g⟩
    · exact gap m
    exact (placed 0 _ lq).2 r g ((inner_iff 0 _).mpr iq)
  exact good ⟨germ,active,young,last⟩

end
end Gacs.Paper.Seventeen
