module

public import Gacs.Paper.S17.ScarStock

/-! §17.2(1). Spend a real Purge and terminal interval per step of the old-stock search. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen Gap15
open Locus
namespace Scan
variable {l h : ℤ} {m k : ℕ} {u : Time} {j : Bool}
variable (q : Scan f (Set.Ico l h) a b)
    (clock : LastClock A) (kill : Purging A)
    (probe : ∀ x ∈ Set.Ico (l-A.M.B) (h+A.M.B), Locus.Column A x a b)
    (seen : ∀ x ∈ Set.Ico (l-A.M.B) (h+A.M.B), ∀ v ∈ Set.Icc a b, viewed A x v)
    (left : member A (l-A.M.B) u) (right : member A h u)
    (past : a+s.high < u)
include q clock kill probe seen left right past

set_option maxRecDepth 4096 in
/-- One-body backward steps keep one physical orientation.
At each visit the tested nonmember had already displaced any
potential member at the observed date, including for straddles. -/
theorem moves_old (site : x ∈ Set.Ico l h)
    (enough : u+oldLag s k ≤ t) (time : t ≤ b) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m+1203*k ≤ lossJ s)
    (room : (k:ℤ) ≤ addressRoom s j (Locus.residue A x t)) :
    x+(k:ℤ)*(sign j*A.M.B) ∈ Set.Ico l h := by
  induction k generalizing x t m with
  | zero => simpa using site
  | succ k ih =>
    have pos : x ∈ Set.Ico (l-A.M.B) (h+A.M.B) := by
      rw [Set.mem_Ico] at site ⊢; omega
    obtain ⟨w,late,eq⟩ := old_lag ((add_lt_add_left past _).trans_le enough)
    have price : oldLag s (k+1) = oldLag s k + 533*s.high := by simp [oldLag,add_mul]
    rw [price,←add_assoc] at enough
    have cost : u+oldLag s k ≤ w := le_of_add_le_add_right (enough.trans eq.ge)
    have new : u ≤ w := le_self_add.trans cost
    have early : a+A.M.P.upper < u := by rw [(probe x pos).high]; exact past
    have edge : ¬endCell j (atCell A ⟨x,t⟩).toHead := by
      cases j <;> simp only [addressRoom,endCell,endAddr,Locus.residue,
        Bool.false_eq_true,ite_true,ite_false] at room ⊢ <;> omega
    obtain ⟨v,p,_,old,step⟩ := ((probe x pos).short time).next_stock q.work.table
      q.germ clock kill span stock (by omega) edge (early.trans_le new) eq
      (fun v z => seen _ pos v ⟨le_self_add.trans ((early.le.trans new).trans z.1),
        z.2.trans time⟩)
    have loc : Gap15.near A x j ∈ Set.Ico (l-A.M.B) (h+A.M.B) := by
      rw [Set.mem_Ico] at site ⊢
      unfold Gap15.near Ten.shift
      cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    have view := seen _ loc u ⟨le_self_add.trans early.le,((new.trans p.1).trans p.2).trans time⟩
    have atStart := ((probe _ loc).short (p.2.trans time)).old_role q.work.table
      q.germ (p.2.trans span) old (by omega) early (new.trans p.1) view
    have point := Locus.between_members q.ground left right loc atStart.1 atStart.2
    have reserve : (k:ℤ) ≤ addressRoom s j (Locus.residue A (Gap15.near A x j) v) := by
      rw [step]
      cases j <;> simp only [addressRoom,sign,Bool.false_eq_true,ite_true,ite_false] at room ⊢ <;>
        omega
    have out := ih point (cost.trans p.1) (p.2.trans time) (p.2.trans span) old
      (by omega) reserve
    rw [show x+((↑(k+1:ℕ)):ℤ)*(sign j*A.M.B) =
        Gap15.near A x j+(k:ℤ)*(sign j*A.M.B) by
      cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact out
end Scan

end
end Gacs.Paper.Seventeen
