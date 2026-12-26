module

public import Gacs.Paper.S17.OldArrives
public import Gacs.Paper.S17.RepeatPitch

/-! G → 16.1–3. On a repeated missing pitch the entire approach is free of displaced high nonmembers. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Every old nonmember within reach can be tested directly
at a claimed earlier date. Twenty-two Q upper dwells include
the delayed phase as well as all 14.3 calls. -/
theorem old_delay {n : ℕ} (paid : 25*n ≤ s.Q) :
    oldLag s n ≤ spanCost s 22 ∧ 15000000*s.Q + 1203*n ≤ Gap15.lossJ s := by
  constructor
  · unfold oldLag spanCost
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by omega : n*533 ≤ 22*s.Q)
  unfold Gap15.lossJ Gap15.budgetJ
  rw [show Gap15.attribUnits = 846302829 by decide]
  omega

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
variable {o : ℤ} {m i k : ℕ} {w : Event}

/-- No member-returning old stock can be responsible for a
second missed observation. A current interior member which
sees such stock can invoke the very same test. -/
theorem cannot_be_old (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (late : a+j.s.high < u) (time : u+spanCost j.s 22 ≤ t) (before : t ≤ b)
    (prior : ¬atIndex j.r j.h o i u) {dir : Bool}
    (r : Approach j.A o x (Nineteen.place j.s o i) t dir k)
    (paid : 25*k ≤ j.s.Q)
    (old : Mature (atCell j.A ⟨x,t⟩) (15000000*j.s.Q)) : False := by
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl j.ground g.dry g.old g.span
  obtain ⟨delay,phase⟩ := old_delay paid
  obtain ⟨act,base⟩ :=
    r.occupies (j.protocol f).table j.orders (realClock j) (actualPurge j) scan
      (fun _ dist _ d => j.see g dist d.1 d.2) g.span paid old phase late
      ((add_le_add_right delay _).trans time) before
  exact prior (j.already act base)

/-- The displaced precursor is therefore a real member, with
its original directed grant route. No remaining nonmember or
hypothetical clock values are allowed in this conclusion. -/
theorem true_member (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (inside : i < j.s.Q) (late : a+j.s.high < u) (time : u+spanCost j.s 22 ≤ t)
    (prior : ¬atIndex j.r j.h o i u)
    (chain : Precursory j.A a o (Nineteen.place j.s o i) t b m w k) :
    (atCell j.A ⟨w.x,t⟩).kind = .member := by
  by_contra old
  obtain ⟨n,nk,dir,route⟩ := approach chain.base inside chain.reached.reach
  have warm := late.trans_le (le_self_add.trans time)
  have bound := (j.mature_precursor f g warm chain old).1
  exact j.cannot_be_old f g late time (chain.alive.1.trans chain.reached.ordered) prior route
    ((Nat.mul_le_mul_left 25 nk).trans chain.near) bound

end Stage

end
end Gacs.Paper.Frontier
