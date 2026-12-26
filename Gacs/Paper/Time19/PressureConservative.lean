module

public import Gacs.Paper.Time19.PressureReportBound

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {f : ℕ → ℕ}

def measured (e : Round g) (c : ℤ) (i : Address e.j.s) (a w : ℕ) (t : Time) :=
  a ≤ (col e.j c i.val t).core.val.stageStart.val ∧
    (sizeAt e c i t ≤ w ∨ a + 10*sizeAt e c i t ≤ datedAge e c i t)

theorem measured.eq {a w : ℕ} (h : measured e c i a w q)
    (same : e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) q) :
    measured e c i a w t := by
  unfold measured sizeAt datedAge col Stage.data
  rw [same]
  exact h

theorem measured.next {a w : ℕ} (old : measured e c i a w q) (seed : Seeded)
    (cap : b ≤ e.stop) (clear : steady e c b) (book : records e c b f)
    (pairs : ∀ u ≤ b, pairedAt e c u) (mid : i.val = center e.j.s)
    (st : stands e c i q) (early : q ≤ b)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b)) : measured e c i a w b := by
  have now := clear.stay seed cap st early le_rfl
  have good := st.ready seed clear cap early
  have bound := reportBound seed (early.trans cap) (clear.earlier early) (book.before early)
    (fun _ h => pairs _ (h.trans early)) st mid
  have after := agesForward seed cap clear st early
  obtain ⟨_,age,size,_⟩ := readout act st.on now.on
  obtain ⟨first,slow⟩ := old
  constructor
  · have starts := (captured act st.on now.on).2.1
    rw [starts,stageUpdate]
    split
    · exact first.trans (st.valid seed (early.trans cap) (clear.earlier early)).2.1
    exact first
  unfold sizeAt
  rw [size]
  unfold sizeStep
  dsimp only
  split
  · rename_i event
    right
    have event := event.2
    have due : datedAge e c i q + 2 = threshold (col e.j c i.val q) := by
      change (ageOut (atCol e.j c i.val q)).val = datedAge e c i q+1 ∧
        (ageOut (atCol e.j c i.val q)).val+1 = threshold (col e.j c i.val q) at event
      omega
    have mark := good.2.1 (by exact (Nat.lt_succ_self _).trans_eq due)
    unfold threshold at due
    rw [mark,Nat.add_sub_cancel_left] at due
    have huge : 400000000 * sizeAt e c i q ≤
        ((installed g).lev e.j.n).plan.R*(col e.j c i.val q).core.val.size.val := Nat.mul_le_mul_right _ (huge g)
    have pos : 0 < sizeAt e c i q := good.2.2.1
    change a+10*reading e c i q ≤ _
    omega
  exact slow.imp_right (fun h => h.trans after)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
