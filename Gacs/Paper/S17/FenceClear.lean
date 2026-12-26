module

public import Gacs.Paper.S17.FenceAdvance

/-! §17.2(1–2). Purge removes wrong members and late nonmembers throughout the opening including the off-grid seats. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

set_option maxRecDepth 4096 in
/-- Repeated observations need neither a simultaneous row
nor permanent support outside. Each step preserves the actual
index displacement on the signed ray. -/
theorem through_opening (guard : pass A I o K a c b) (kill : Purging A)
    (loc : x ∈ I) (end' : t ≤ b)
    (e : c+46*A.M.P.upper+(n:Time)*(266*A.M.P.upper) ≤ t)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) m)
    (cap : m+402*n ≤ 40000) (r : (n:ℤ) ≤ addressRoom s j (Locus.residue A x t)) :
    x+(n:ℤ)*(sign j*A.M.B) ∈ I := by
  induction n generalizing x t m with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at e
    have ne : ¬endCell j (atCell A ⟨x,t⟩).toHead := by
      cases j <;> simp only [addressRoom,endCell,endAddr,Locus.residue,
        Bool.false_eq_true,ite_true,ite_false] at r ⊢ <;> omega
    obtain ⟨u,q⟩ := exists_add_of_le (le_add_self.trans e : 266*A.M.P.upper ≤ t)
    rw [add_comm] at q
    have early := le_of_add_le_add_right (e.trans q.le)
    obtain ⟨next,v,stamp,str,lag,move⟩ := w.advance guard kill loc
      (le_self_add.trans early) q.symm end' bad old (by omega) ne
    have left : (n:ℤ) ≤ addressRoom s j (Locus.residue A (near A x j) v) := by
      rw [move]
      cases j <;> simp only [addressRoom,sign,Bool.false_eq_true,ite_true,ite_false] at r ⊢ <;>
        omega
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
        near A x j+(n:ℤ)*(sign j*A.M.B) by
      cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih next (stamp.2.trans end') (early.trans stamp.1) str lag (by omega) left

/-- By the 21st backward pitch the width is exhausted.
Consequently every member or live actor within 31,558 ages
of Finish in the opening has the designated colony name. -/
theorem cleared (guard : pass A I o K a c b) (kill : Purging A)
    (loc : x ∈ I) (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (active : (atCell A ⟨x,t⟩).kind.live) (old : durable (atCell A ⟨x,t⟩) 31558) :
    Twelve.colony x (atCell A ⟨x,t⟩).toHead = o := by
  by_contra bad
  obtain ⟨j,q⟩ := far_side (atCell A ⟨x,t⟩).toHead w.room
  have time : c+46*A.M.P.upper+(delta:Time)*(266*A.M.P.upper) ≤ t := by
    rw [show c+46*A.M.P.upper+(delta:Time)*(266*A.M.P.upper) =
      c+5632*A.M.P.upper by unfold delta;push_cast;ring]
    exact late
  have hit := w.through_opening guard kill loc end' time ⟨active,bad⟩ old
    (by decide) (j:=j) q
  have absurd := w.short _ hit x loc
  rw [add_sub_cancel_left] at absurd
  cases j <;> simp [sign,abs_mul] at absurd
end Fence

end
end Gacs.Paper.Seventeen
