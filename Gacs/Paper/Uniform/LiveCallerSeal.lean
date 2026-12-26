module

public import Gacs.Paper.Uniform.LiveCallerAnchor

/-! §19.11. No later repetition, commit, restore or display targets this candidate's narrow register. A different pass may be active, with arbitrary old operands and prior contents. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last
variable {i : ℕ} {j : Fin 3} {b : Bool}
variable {width aux : ℕ} (c : Command w.s width aux)

theorem laterPass (j : Fin 3) (b : Bool)
    (pos : Desk.Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (late : (j.val+1)*w.passCost ≤ t) :
    driver (w.after c t) (slot j b) .keep := by
  apply spare (by fin_cases j <;> cases b <;> decide) (.inl (by have := (ownSlot j b).1; omega))
  · exact fun u eq => (Recover.Receiver.afterOnly w c t u eq).1.1
  have reg (q : Task) (g : Scalar.Regular q) : Scalar.spare q (slot j b) :=
    fun u h => (g u h).2 _ (ownSlot j b).1
  by_cases e : t < 3*w.passCost
  · have d : j.val ≠ t / w.passCost :=
      Nat.ne_of_lt ((Nat.le_div_iff_mul_le (ReadBack.positive w)).mpr late)
    have u := (Nat.div_lt_iff_lt_mul (ReadBack.positive w)).mpr e
    rw [Visit.after,ite_eq_left e]
    rcases Scalar.passCases w c (t/w.passCost) (t%w.passCost) with idle | ⟨z,h⟩
    · exact reg _ idle
    rw [h]
    refine Scalar.encoder _ _ _ _ _ pos ok (.inl rfl) (.inl (by unfold Slot.vote;omega)) ?_
    cases b <;> simp [Warp.away,slot,Live.low,Live.high,Slot.vote,Slot.box,Systematic.relay,Slot.work] <;> omega
  exact reg _ (Scalar.pastCases w c t (le_of_not_gt e))

def command (j : Fin 3) (w : Visit) (b : Bool) (t : ℕ) : Act :=
  if t = within w j (pulse w j b) then .copy (none,input b) else .keep

theorem since (j : Fin 3) (v : valid w.s w.addr.toNat b) (setup : w.setup = 305)
    (pos : Desk.Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (late : within w j (pulse w j b) ≤ t) :
    driver (w.after c t) (slot j b) (command j w b t) := by
  have q : pulse w j b < w.code := by
    unfold Visit.code; rw [setup];exact edgeInside ok j v
  unfold command
  split
  next h => rw [h,replay c _ q]; exact fires j v
  rename_i diff
  by_cases far : (j.val+1)*w.passCost ≤ t
  · exact laterPass c j b pos ok far
  rw [← finish] at far
  let a := t - within w j 0
  have l : pulse w j b < a := by unfold a within at *;omega
  have e : t = within w j a := by unfold a within at *;omega
  have h : a < w.code := by unfold within at *;omega
  rw [e,replay c j h]
  exact finished j v ok l

end Last

end
end Gacs.Paper.Uniform.Live.Caller

