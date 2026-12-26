module

public import Gacs.Paper.Frontier.ReceiptTransitHeld

/-! §18.1. Force occupancy through the front under continuous demand. Delayed openings are charged separately by age. -/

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
variable {w : Time} (run : Service A axis takeAt lo hi q)
include run

theorem Service.cut (after : lo ≤ w) (endAt : t ≤ hi) (span : w ≤ t) :
    Service A axis takeAt w t q where
  run i l r :=
    let b := run.run i l r
    ⟨b.ground,span,fun d h => b.live d ⟨after.trans h.1,h.2.trans endAt⟩,
      fun d h => b.tests d ⟨after.trans h.1,h.2.trans endAt⟩⟩
  legal d h := run.legal d ⟨after.trans h.1,h.2.trans endAt⟩
  step i l r a b x y := run.step i l r a b (after.trans x) (y.trans endAt)

omit run in
theorem Enabled.cut (flame : Enabled A axis takeAt lo hi q)
    (after : lo ≤ w) (endAt : t ≤ hi) : Enabled A axis takeAt w t q :=
  fun i l r a b x y => flame i l r a b (after.trans x) (y.trans endAt)

theorem crowd {m : ℤ} {t : Time} (bounds : 0 ≤ i ∧ i ≤ m ∧ m < q)
    (steady : ∀ d ∈ Set.Icc lo hi, L d i ≠ none)
    (late : lo+((m-i).toNat:Time)*(2*A.M.P.upper) ≤ t) (last : t ≤ hi) :
    L t m ≠ none := by
  rcases bounds.2.1.eq_or_lt with rfl|moved
  · exact steady _ ⟨le_self_add.trans late,last⟩
  have dec : (m-1-i).toNat < (m-i).toNat := by omega
  have paid : lo+2*A.M.P.upper ≤ t := by
    have h : 1 ≤ (m-i).toNat := by omega
    simpa using (show lo+((1:ℕ):Time)*(2*A.M.P.upper) ≤ t by
      exact le_trans (by gcongr) late)
  obtain ⟨u,l,ut,time,gate⟩ := serviceAt run (i:=m) (by omega) paid last
  obtain ⟨p,h⟩ := Option.ne_none_iff_exists'.mp
    (crowd (by omega) steady (speed dec late time) (ut.le.trans last))
  have := (gate.old h).start
  obtain ⟨a,out,_⟩ := gate.passing h (by omega)
  exact Option.ne_none_iff_exists'.mpr ⟨a,out⟩
termination_by (m-i).toNat

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



