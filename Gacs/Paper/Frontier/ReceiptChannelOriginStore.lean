module

public import Gacs.Paper.Frontier.ReceiptChannelOriginWire

/-! §18.1. Read each acknowledged utility packet and the exact address of
its issue from the old row. The projection excludes a post by a nonmember. -/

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
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
open Reserve.Bus Loading.Post
local notation "Bank" => Caller.bank a.frame j.n
variable {v T : Time} {h : ℤ}

def datum (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)) (j : Stage a.design δ)
    (r : Line) (i : ℤ) (z : j.L.S) (bit : Bool) :=
  (Caller.bank a.frame j.n z).narrow (registerAt r.k (r.land j.s i) bit)

/-- When a slot contains this home, identify an actual old donor read
in the time range. Other target addresses need no correct data bits. -/
def Covers (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)) (j : Stage a.design δ)
    (r : Line) (f : Live.Field) (w T : Time) (h i : ℤ) (z : j.L.S) :=
  ∀ b : Token, b.home = h → tap a j r f i z = some b →
    ∃ m n, w < m+j.s.high ∧ n ≤ T ∧ PhysicalRead j.A (r.site h) m n ∧
      r.ink j.s b = Live.issued (Live.face (j.cell (j.h (r.site h) m)).2
        (Caller.bank a.frame j.n (j.h (r.site h) m)).fresh) f ∧
      (f = .util → ∀ bit, datum a j r i z bit =
        (Caller.bank a.frame j.n (j.h (r.site h) m)).narrow (Slot.box Slot.util bit))

theorem inject {l : Bool} (valid : Mail.within j.s (r.raw b).home)
    (hit : write r j.s l (L u i) = some (r.parcel j.s l b)) (ok : Valid a j r f u) :
    L u i = some b := by
  obtain ⟨z,seen,same⟩ := Option.map_eq_some_iff.mp hit
  have eq := congrArg (r.read j.s) same
  rw [readInk (ok.range.home seen),readInk valid] at eq
  rw [seen,eq]

private theorem postHere {s : Level} {c : Ten.Input Card} {l d : Bool}
    {z : Live.Stamp} (did : Live.edit s .guarded c d l f = .post z) :
    c.center.here.member = true := by
  by_contra no
  have tag := (Live.Desk.Wave.startsHere did).1
  subst l
  have m : Live.post s .guarded c d f = none := by simp [Live.post,Bool.eq_false_iff.mpr no]
  simp only [Live.edit,m,Bool.not_false,↓reduceIte,Option.getD_none] at did
  rw [Live.move] at did
  split_ifs at did
  cases code : (Live.incoming s c d false f).letter <;> rw [code] at did <;> contradiction

theorem postAddress (on : sites i) (here : (X (cells i) u).center.here.addr =
      Mail.place j.s k (r.loc j.s i))
    (who : (X (cells i) u).center.here.member = true ↔ r.role j.s i)
    (valid : Mail.within j.s (r.raw b).home)
    (did : Live.edit j.s .guarded (X (cells i) u) k (turn i) f = .post (r.parcel j.s (turn i) b)) :
    b.home = i := by
  have mem := who.mp (postHere did)
  obtain ⟨leg,new⟩ := Live.Desk.Wave.startsHere did
  have place := Mail.onto j.s k (rearPlace on mem leg).1
  have same := congrArg (fun z : Live.Stamp => (z.target:ℤ)) new.symm
  change ((X (cells i) u).center.here.addr.toNat:ℤ) = ((codeAt b).target:ℤ) at same
  rw [here,Int.toNat_of_nonneg place.1,Line.ink,Drain.packet,Mail.target _ _ _ valid,Mail.unique] at same
  rw [spot,leg] at same
  simp [Line.raw] at same
  omega

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
