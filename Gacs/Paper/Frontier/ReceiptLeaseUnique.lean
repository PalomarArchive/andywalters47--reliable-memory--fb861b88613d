module

public import Gacs.Paper.Frontier.ReceiptLeaseDry

/-! §18.4. When the penultimate sending register is permanently blank, allow one already sampled dwell. Any later holding observations must refer to exactly the same stamp. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable {w d : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (start : lo ≤ w)
    (no : NoStart A axis takeAt w hi q)

include run size start no

theorem samePause {a : Token} (dry : ∀ r ∈ Set.Icc d hi, L r (q-1-1) = none)
    (fromD : w ≤ d) (gap : d+H ≤ u) (next : u ≤ v)
    (first : ReservedAt A axis takeAt hi q u a)
    (second : ReservedAt A axis takeAt hi q v p) : a = p := by
  by_contra ne
  have raw : L u (q-1) ≠ some p := by rw [first.seen];simp [ne]
  obtain ⟨r,endAt,act,_⟩ := second.call
  have last := act.before.le.trans endAt
  obtain ⟨x,y,_,yv,fresh,call,old,put⟩ :=
    arose (run.run (q-1) (by omega) (by omega)) (ack:=fun z => takeAt (q-1) z = some p)
      ((start.trans fromD).trans (le_self_add.trans gap)) raw next last second.seen
  have early := (lt_of_add_lt_add_right (gap.trans_lt fresh)).le
  have low := fromD.trans early
  have high := yv.trans last
  rcases (run.step (q-1) (by omega) (by omega) x y (start.trans low) high call).causes
    with shift|post|held
  · have rear := (shift.source _ put).resolve_right (fun stay => old stay.1)
    rw [dry x ⟨early,call.before.le.trans high⟩] at rear
    contradiction
  · exact no _ _ low high call post.1 post.2.2
  exact old (held.stays.symm.trans put)

include flame

theorem dries (room : w+37*(q.toNat:Time)*H ≤ hi) :
    ∀ r ∈ Set.Icc (w+37*(q.toNat:Time)*H) hi, L r (q-1-1) = none := by
  let cut := w+20*(q.toNat:Time)*H
  have spend : cut+17*(q.toNat:Time)*H = w+37*(q.toNat:Time)*H := by unfold cut;ring
  have off : NoStart A axis takeAt cut hi q := fun _ _ low => no _ _ (le_self_add.trans low)
  obtain ⟨u,z,due,time,seen⟩ := findLease run flame size (start.trans le_self_add) off
    (spend.le.trans room)
  obtain ⟨t,last,issue,extra⟩ := seen.call
  have enough : w+18*(q.toNat:Time)*H+((q-1-1+1).toNat:Time)*(2*H) ≤ u := by
    refine le_trans ?_ due
    calc
      _ ≤ w+18*(q.toNat:Time)*H+(q.toNat:Time)*(2*H) := by gcongr;omega
      _ = cut := by unfold cut;ring
  intro r date
  exact neverMore run flame size start no (by omega) enough
    (issue.before.le.trans last) extra.rear r ⟨time.le.trans (spend.le.trans date.1),date.2⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


