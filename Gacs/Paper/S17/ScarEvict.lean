module

public import Gacs.Paper.S17.ScarChase

/-! §17.2(1). After a charged 21-step search, even an off-grid nonmember is well before Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen Gap15 Locus
variable {l h : ℤ} {u : Time}

set_option maxRecDepth 4096 in
/-- Two member letters in the same observed row are the only
retention premise. Neither is presumed still alive at the stop. -/
theorem Scan.no_aged (q : Scan f (Set.Ico l h) a b)
    (clock : LastClock A) (kill : Purging A)
    (probe : ∀ x ∈ Set.Ico (l-A.M.B) (h+A.M.B), Locus.Column A x a b)
    (seen : ∀ x ∈ Set.Ico (l-A.M.B) (h+A.M.B), ∀ v ∈ Set.Icc a b, viewed A x v)
    (left : member A (l-A.M.B) u) (right : member A h u)
    (past : a+s.high < u) (site : x ∈ Set.Ico l h)
    (enough : u+oldLag s delta ≤ t) (time : t ≤ b) (span : t ≤ a+reachSpan s)
    (live : (atCell A ⟨x,t⟩).kind.live) (no : (atCell A ⟨x,t⟩).kind ≠ .member) :
    (atCell A ⟨x,t⟩).age.val + 6463 < s.U-1 := by
  by_contra! old
  obtain ⟨j,dir⟩ := far_side (atCell A ⟨x,t⟩).toHead q.room
  have limit : 6463+1203*delta ≤ lossJ s := by
    have bound := q.room
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    unfold delta
    omega
  have out := q.moves_old (j:=j) clock kill probe seen left right past site enough time span
    ⟨live,no,old⟩ limit dir
  have absurd := q.short _ out _ site
  rw [add_sub_cancel_left] at absurd
  cases j <;> simp [sign,abs_mul] at absurd

end
end Gacs.Paper.Seventeen
