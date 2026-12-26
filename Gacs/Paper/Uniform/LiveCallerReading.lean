module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveCallerStaging

/-! §19.7. A live right neighbor contributes its actual Cpt terminal on each deterministic preparation. Neither motion nor availability of old scratch changes that input. Absence masks the terminal, and the random pass has no contribution on the control prefix. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun Twenty Live.Desk
open Last
namespace Ballots
variable {u j t r n : ℕ} {l : Option (Fin 3)}

def supplied (q : Ten.Input View) : Option (Fin 3) → Bool
  | none => false
  | some _ => (q.side true).head.live && (q.side true).bit

theorem terminal (q : Ten.Input View) (task : Task) (base : Orders)
    (d : driver task Header.prepared (.copy (some true,Ribbon.cpt))) :
    weave q (visible (narrowRow base ((task.pending.map Recover.Receiver.program).getD {}) task.pending)
      (fun r => (q.side r).head.live)) Header.prepared =
      ((q.side true).head.live && (q.side true).bit) := by
  have sel : narrowRow base ((task.pending.map Recover.Receiver.program).getD {}) task.pending =
      Live.merge (mirror base) (Last.draw task) := by
    unfold narrowRow Last.draw
    cases task.pending <;> rfl
  have g : Ribbon.stored Header.prepared = true := by decide
  have h : lines (q.side true) Ribbon.cpt = (q.side true).bit := rfl
  rw [sel]
  cases z : (q.side true).head.live <;>
    simp [weave,visible,Live.merge,mirror,d.1,d.2,g,screen,actBit,copyShown,absent,z,atSide,h]

theorem sampled (e : PaidFor s) (l : Option (Fin 3)) (inside : j < Desk.stem Access.fixed s)
    (q : Ten.Input View) (aux : ℕ) (adv : Bool)
    (member : q.center.head.member = true) (addr : q.center.head.addr = ↑j)
    (day : q.center.head.age = n) (lo : pulseAt s l - 2 ≤ n) (hi : n ≤ pulseAt s l) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false adv).mail.narrow Header.prepared =
      if n = pulseAt s l - 2 then supplied q l else q.center.old.narrow Header.prepared := by
  have g := computes (s:=s) q aux member addr day (by have := times l e; omega)
  have young : q.center.head.age < s.process := by rw [day]; have := times l e; omega
  split
  next h =>
    have d : driver (selected s ⟨.guarded,305,aux⟩ q) Header.prepared (copyOrZero l) := by
      rw [g,h]; exact load e l inside
    cases l with
    | none => exact Last.call _ _ _ _ _ (Last.early _ _ young) (by decide) (by decide) Local.fill d
    | some l =>
      rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by decide)]
      dsimp only [rawIssue]
      rw [Protection.outside (Last.early ⟨.guarded,305,aux⟩ q young)]
      exact terminal q _ _ d
  next h =>
    exact Last.call _ _ _ _ _ (k:=Header.prepared) (Last.early _ _ young) (by decide) (by decide) Local.keep
      (by rw [g];exact stay e l j (by omega) hi)

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

