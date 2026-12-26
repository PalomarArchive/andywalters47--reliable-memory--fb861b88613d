module

public import Gacs.Paper.Frontier.ReceiptTrack

/-! §18.2. Every chosen Util arrival has a specific old peer stamp, on a real edge. It reads the paired scalar register, with stamp age and address unchanged. A registered address by itself says nothing about previous periods. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post

variable {s : Level} {v : Ten.Input View} {d : Bool} {p : Ref}

def offer (s : Level) (v : Ten.Input View) (d : Bool) :=
  Live.arrival s .guarded (Live.ports v View.card) d

theorem oldStamp (h : (offer s v d).util = some p) :
    let z := Live.ports v View.card
    ∃ a, (incoming s z (!d) true .util).letter = some a ∧ v.center.head.addr = a.target ∧
      p = (some d,(incoming s z (!d) true .util).bank) := by
  intro z
  change (addressed s .guarded z (!d) .util).map Prod.snd = some p at h
  simp only [Live.addressed,show (Reading.guarded == Reading.literal) = false by rfl] at h
  cases b : (incoming s z (!d) true .util).letter with
  | none => simp [b] at h
  | some a =>
    rw [b] at h
    change (if z.center.here.member && z.center.here.addr == (a.target:ℤ) then
      some (a,some (!(!d)),(incoming s z (!d) true .util).bank) else none).map Prod.snd = some p at h
    rw [Bool.not_not] at h
    split at h
    next yes =>
      have addr := (Bool.and_eq_true _ _).mp yes
      exact ⟨a,rfl,eq_of_beq addr.2,(Option.some.inj h).symm⟩
    contradiction

def lane (s : Level) (v : Ten.Input View) (d l : Bool) :=
  path (edge s v.center.head (v.side d).head d (v.adjacent d)) true true = some l

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

