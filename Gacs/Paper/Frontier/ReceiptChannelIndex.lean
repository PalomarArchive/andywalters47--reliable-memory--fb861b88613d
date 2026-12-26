module

public import Gacs.Paper.Frontier.ReceiptChannelPin

/-! §18.1. The projected two-bank index has width Q+L with L ≤ Q.
Only actual columns can hold ink. Both physical arms, when present, are live
nonmembers and can carry the original slot even outside the address range. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {s : Level} {r : Line} {f : Live.Field} {i h y : ℤ} {c : Ten.Input Card}
  {p b : Token} {x : Lane}

theorem seamRange (r : Line) (s : Level) :
    r.q s ≤ r.seam s ∧ r.seam s ≤ r.q s + r.L := by
  unfold Line.seam
  split <;> omega

theorem lastHalf (r : Line) (s : Level) (e : r.q s + r.L ≤ i) :
    r.land s i = true := decide_eq_true ((seamRange r s).2.trans e)

theorem firstHalf (r : Line) (s : Level) (e : i < r.q s) :
    r.land s i = false := decide_eq_false (by have := (seamRange r s).1;omega)

theorem spot (r : Line) (s : Level) (i : ℤ) :
    r.loc s i = if r.land s i then i-r.L-r.q s else i-r.L := by
  unfold Line.loc; split <;> omega

theorem rearPlace (active : r.inside s i) (mem : r.role s i) (w : r.land s i = false) :
    Mail.within s (r.loc s i) ∧ i < r.q s := by
  rw [spot,ite_eq_right (by simp [w])]
  have a := active.1
  have low : i < r.q s := mem.resolve_right (by
    intro e; exact Bool.false_ne_true (w.symm.trans (lastHalf r s e)))
  refine ⟨?_,low⟩
  unfold Mail.within; unfold Line.q at low; omega

theorem rawEq {r : Line} (h : r.raw p = r.raw b) : p = b := by
  cases p; cases b
  simp only [Line.raw,Token.mk.injEq] at h
  congr <;> first | exact h.2.1 | exact h.2.2 | omega

theorem readInk {l : Bool} (ok : Mail.within s (r.raw p).home) : r.read s (r.parcel s l p) = p := by
  have seen := ClearLine.decode_packet (s:=s) (p:=r.raw p) (k:=r.k) (l:=l && r.touches) ok
  apply rawEq (r:=r)
  rw [Line.raw,Line.read]
  dsimp only
  rw [add_sub_cancel_right]
  exact seen

/-- The arm is on exactly one side. Both end addresses are measured outward. -/
theorem geom {front rear : Face} {adj : Bool} (live : rear.live = true)
    (siteAt : rear.addr = Mail.place s r.k (r.loc s i))
    (side : front.live = true)
    (peer : front.addr = Mail.place s r.k (r.loc s (i+1)))
    (gap : r.land s i ≠ r.land s (i+1) → r.L = 0 → adj = r.touches) :
    edge s rear front r.k adj = if r.land s i = r.land s (i+1) then .same else r.across := by
  have width := (stages s).1
  rw [edge,live,side,siteAt,peer]
  simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  split
  next aligned =>
    rw [ite_eq_left]
    rw [←Mail.sweep,Mail.unique] at aligned
    unfold Line.loc at aligned
    unfold Line.q at aligned
    split at aligned <;> split at aligned <;> simp_all only [Bool.not_eq_true] <;> omega
  next cross =>
    have n : r.land s i ≠ r.land s (i+1) := by
      intro same
      apply cross
      rw [←Mail.sweep,Mail.unique,Line.loc,Line.loc,same];omega
    have w : r.seam s = i+1 := by unfold Line.land at n; simp at n; omega
    rw [ite_eq_right n,spot,spot,firstHalfAt w,secondHalfAt w]
    simp only [Bool.false_eq_true,↓reduceIte]
    have gt := gap n
    by_cases emp : r.L = 0
    · have ag := gt emp
      have ix : i+1 = (s.Q:ℤ) := by unfold Line.seam Line.q at w; split at w <;> omega
      rw [ag]
      unfold Line.q Line.across
      cases e : r.k <;> cases h : r.touches <;>
        simp [Mail.place,dir,Live.endAddr,emp,show (s.Q:ℤ)=i+1 from ix.symm]
    have sep : r.touches = false := by simp [Line.touches,emp]
    rw [Line.across,sep];simp only [Bool.false_eq_true,↓reduceIte]
    unfold Line.seam Line.q at w
    unfold Line.q
    split at w <;> cases e : r.k <;> simp only [Mail.place,dir,Live.endAddr,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,Int.mul_one,Int.mul_neg_one] <;> split_ifs <;> first | rfl | omega
where
  firstHalfAt (d : r.seam s = i+1) : r.land s i = false := decide_eq_false (by omega)
  secondHalfAt (d : r.seam s = i+1) : r.land s (i+1) = true := decide_eq_true d.le

theorem flip (s : Level) (d : Bool) (x y : Face) (adj : Bool) :
    edge s y x (!d) adj = edge s x y d adj := by
  have inv : x.addr = y.addr + dir (!d) ↔ y.addr = x.addr + dir d := by
    cases d <;> simp only [dir,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega
  unfold edge
  dsimp only
  rw [Bool.not_not, Bool.or_comm]
  simp only [inv,and_comm,and_assoc,or_comm]

theorem shifted (ok : (r.L:ℤ) ≤ p.home) (bnd : p.home < r.q s) :
    Mail.within s (r.raw p).home := by
  unfold Line.q at bnd
  change 0 ≤ p.home-r.L ∧ p.home-r.L < (s.Q:ℤ)
  omega

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
