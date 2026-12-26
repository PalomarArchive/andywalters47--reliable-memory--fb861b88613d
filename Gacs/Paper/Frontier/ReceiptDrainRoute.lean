module

public import Gacs.Paper.Frontier.ReceiptDrainLedger

/-! §18.1. Physical old-window operands across two ordinary rows, with separated external ends. In the guarded reader, the outgoing age lane also requires the priced sends on that row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

structure Route (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (lo hi : Time) : Prop where
  sender : File a j fromRow k lo hi
  receiver : File a j intoRow k lo hi
  contact : ∀ n, n+1 = j.s.Q → Seam a j (fromRow n) (intoRow 0) lo hi k
  front : emptyBack a j fromRow k f lo hi
  rear : ∀ n, n+1 = j.s.Q → ∀ t ∈ Set.Icc lo hi,
    Live.forward j.s (sight a j (intoRow n) t) k true f = none
  credit : creditLine a j fromRow k f lo hi

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable (route : Route a j fromRow intoRow k f lo hi)
include route

theorem sites (l : Bool) : File a j (pathAt fromRow intoRow l) k lo hi := by
  cases l
  · exact route.sender
  exact route.receiver

theorem positions (live : within j.s i) :
    MemberRun j.A (Cells i) lo hi := by
  obtain ⟨n,l,on,rfl⟩ := splitPos a j live
  rw [atPitch a j on l]
  exact ((sites a j route l).members _ on).run

variable (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
include on low last call

theorem coords :
    (X (pathAt fromRow intoRow l n) u).center.here.addr = Live.Mail.place j.s k n ∧
    (X (pathAt fromRow intoRow l n) u).center.here.age =
      ageAt j (pathAt fromRow intoRow l n) u ∧
    (X (pathAt fromRow intoRow l n) u).center.mail =
      box a j (j.h (pathAt fromRow intoRow l n) u) := by
  have col := (sites a j route l).members _ on
  obtain ⟨mem,head⟩ := oldRack a j call (col.run.live _ ⟨low.trans call.before.le,last⟩)
  rw [head]
  exact ⟨col.place u ⟨low,call.before.le.trans last⟩,rfl,mem⟩

theorem enters (offAt : intact a j fromRow intoRow k f u) :
    (Live.incoming j.s (X (pathAt fromRow intoRow l n) u) k l f).letter =
      showAt j.s k l (J u (Drain.offset j.s l n-1)) := by
  cases n with
  | zero =>
    cases l
    · have current := route.front u ⟨low,call.before.le.trans last⟩
      rw [off a j (by simp [within,Drain.offset])]
      exact current
    obtain ⟨h,lastSite⟩ : ∃ h, h+1 = j.s.Q := ⟨j.s.Q-1,by omega⟩
    have pos : Drain.offset j.s true (0:ℕ)-1 = Drain.offset j.s false h := by
      simp [Drain.offset];omega
    rw [pos]
    have moved := atBank a j (route.contact _ lastSite) f call low last
    have sender : box a j (j.h (fromRow h) u) k false f =
        showAt j.s k false (J u (Drain.offset j.s false h)) :=
      oldBank a j (n:=h) (l:=false) offAt (by omega)
    rw [sender] at moved
    exact moved.trans (by cases J u (Drain.offset j.s false h) <;> rfl)
  | succ m =>
    have pos : Drain.offset j.s l ((m+1:ℕ):ℤ)-1 = Drain.offset j.s l m := by
      unfold Drain.offset;split <;> omega
    rw [pos,←oldBank a j offAt (by omega : m < j.s.Q)]
    cases l
    · exact beforeEdge a j route.sender on low last call
    exact incomingInside a j route.receiver on low last call
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
