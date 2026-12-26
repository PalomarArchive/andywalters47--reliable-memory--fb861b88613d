module

public import Gacs.Paper.Time19.PressurePairBefore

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

theorem common.before (h : common e c b) (early : t ≤ b) : common e c t := by
  obtain ⟨p,ok⟩ := h
  exact ⟨p,fun _ hi => ok _ (hi.trans early)⟩

theorem records.width (book : records e c b f) (early : t ≤ b) (old : stands e c i t) :
    (col e.j c i.val t).core.val.size.val =
      (Stamp.series e.j.s.plan.R f (datedAge e c i t)).width := by
  rw [←book t early i old,stampWidth]

theorem records.noCount (book : records e c b f) (seed : Seeded) (cap : b ≤ e.stop)
    (clear : steady e c b) (st : stands e c i b) (growth : gGrowing (col e.j c i.val b).core.val) :
    (Stamp.series e.j.s.plan.R f (datedAge e c i b+1)).width =
      (Stamp.series e.j.s.plan.R f (datedAge e c i b)).width := by
  have data := st.ready seed clear cap le_rfl
  have after := data.beyond growth
  have no : datedAge e c i b + 2 ≠ (stamp (col e.j c i.val b).core.val).gate := by
    intro bad
    have due := (stampValid (st.valid seed cap clear) data.2.2.1 (huge g)).2.mp bad
    change (col e.j c i.val b).core.val.age.val + 2 = threshold (col e.j c i.val b) at due
    omega
  rw [Stamp.series,←book b le_rfl i st,Stamp.later,ite_eq_right no,Stamp.width_roll]

theorem sameWidth : SameWidth := by
  intro seed g e c b cap clear h pairs
  obtain ⟨f,pay⟩ := h
  have book := uniformRecord seed g e c b cap clear f pay
  rintro ⟨i,k,r,st,close,grow,_,diff⟩
  have before := pairs i k r st close
  have layer : datedAge e c i b ≤ datedAge e c k b ∧
      datedAge e c k b ≤ datedAge e c i b + 1 := before
  apply diff
  apply Fin.ext
  rw [book.width le_rfl st,book.width le_rfl close.2.2.1]
  rcases Nat.eq_or_lt_of_le layer.1 with same|lt
  · rw [same]
  rw [show datedAge e c k b = datedAge e c i b + 1 by omega]
  exact (book.noCount seed cap clear st grow).symm

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
